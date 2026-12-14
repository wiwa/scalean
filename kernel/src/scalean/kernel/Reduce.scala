package scalean.kernel

import scala.annotation.tailrec
import scala.collection.mutable

import Expr.*

/** Weak head reduction for type inference and definitional equality. */
private[kernel] object Reduce:
  import DefEq.isDefEq
  import Infer.{isProposition, typeOf}

  final class Known:
    private[Reduce] val whnfs = mutable.HashMap.empty[Checked, Checked]
    private[Reduce] val whnfCores = mutable.HashMap.empty[Checked, Checked]

    /** Both the constant's universe instance and the term being instantiated belong in the key. */
    private[Reduce] val atLevels = mutable.HashMap.empty[(Expr, Expr), Expr]

  /** Reduce `e` to weak head normal form, reducing arguments only as needed. */
  def whnf(e: Checked)(using Checker): Check[Checked] = e match
    case BVar(_) | FVar(_, _, _) | Sort(_) | Lit(_) | Lam(_, _, _) | Pi(_, _, _) => Right(e)
    case _ => Check.cached(memo.reducts.whnfs, e)(whnfLoop(e))

  /** Compute literal arithmetic before unfolding the operation's definition. */
  @tailrec private def whnfLoop(e: Checked)(using Checker): Check[Checked] =
    whnfCore(e) match
      case Left(error) => Left(error)
      case Right(core) =>
        Literals.reduceNat(core) match
          case Left(error)        => Left(error)
          case Right(Some(value)) => Right(value)
          case Right(None)        =>
            unfoldable(core) match
              case Some(definition) => whnfLoop(unfold(core, definition))
              case None             => Right(core)

  /** `value` still uses the declaration's universe parameters. */
  final case class Unfoldable(head: Const, constant: Constant, value: Expr)

  def unfoldable(e: Expr)(using Checker): Option[Unfoldable] = e.head match
    case head @ Const(name, levels) =>
      for
        constant <- stated.get(name)
        value <- constant.unfolding
        if constant.sig.levelParams.length == levels.length
      yield Unfoldable(head, constant, value)
    case _ => None

  /** Delta reduction requires `definition` to describe the head of `e`. */
  def unfold(e: Checked, definition: Unfoldable)(using Checker): Checked =
    e.reducesTo(atLevelsOf(definition.head, definition.constant, definition.value).applyTo(e.args))

  /** Share the instantiated body or recursor rule across uses of `c` at the same levels. */
  private def atLevelsOf(head: Const, c: Constant, e: Expr)(using Checker): Expr =
    if head.levels.isEmpty then e
    else memo.reducts.atLevels.getOrElseUpdate((head, e), c.at(head.levels)(e))

  /** Performs beta, let, projection, recursor and quotient reduction. Leaves definitions at the
    * head for [[DefEq]] to unfold selectively. With `cheapProj`, a projection can stay stuck
    * because the structure underneath it is reduced with the same restriction.
    *
    * Callers test for progress by comparing the result with `e`.
    */
  def whnfCore(e: Checked, cheapProj: Boolean = false)(using Checker): Check[Checked] = e match
    case BVar(_) | FVar(_, _, _) | Sort(_) | Lit(_) | Lam(_, _, _) | Pi(_, _, _) | Const(_, _) =>
      Right(e)
    case _ =>
      memo.reducts.whnfCores.get(e) match
        case Some(known) => Right(known)
        case None        => reduceCore(e, cheapProj)

  private def reduceCore(e: Checked, cheapProj: Boolean)(using Checker): Check[Checked] =
    /** Cache only the full projection strategy. A cheap result may still reduce. */
    def keep(result: Checked): Checked =
      if !cheapProj then memo.reducts.whnfCores(e) = result
      result

    def step(reduct: Expr): Check[Checked] = whnfCore(e.reducesTo(reduct), cheapProj)
    e match
      case Let(_, _, value, body)                => step(body.instantiate(value)).map(keep)
      case Checked.Proj(typeName, index, struct) =>
        val reducedStruct = if cheapProj then whnfCore(struct, cheapProj) else whnf(struct)
        reducedStruct
          .flatMap(field(typeName, index, _))
          .flatMap:
            case Some(value) => step(value).map(keep)
            case None        => Right(keep(e))
      case Checked.Apps(head, args) =>
        whnfCore(head, cheapProj).flatMap:
          case lam @ Lam(_, _, _)                 => step(beta(lam, args)).map(keep)
          case reducedHead if reducedHead != head => step(reducedHead.applyTo(args)).map(keep)
          case _                                  =>
            // Caching rule attempts here can retain an entry for every constructor encountered.
            byRule(head, args).flatMap:
              case Some(stepped) => step(stepped)
              case None          => Right(e)
    end match
  end reduceCore

  private def byRule(head: Checked, args: List[Checked])(using Checker): Check[Option[Expr]] =
    head match
      case head @ Const(name, _) =>
        stated.get(name) match
          case Some(rec: Constant.Recursor) => reduceRecursor(head, rec, args)
          case Some(quot: Constant.Quot)    => Quot.reduce(quot.kind, args)
          case _                            => Right(None)
      case _ => Right(None)

  /** Substitute arguments for consecutive lambdas in one traversal of the body. */
  private def beta(fn: Expr, args: List[Expr]): Expr =
    @tailrec def go(fn: Expr, taken: Vector[Expr], args: List[Expr]): Expr = (fn, args) match
      case (Lam(_, _, body), arg :: rest) => go(body, taken :+ arg, rest)
      case _                              => fn.instantiate(taken).applyTo(args)
    go(fn, Vector.empty, args)

  /** Recognises constructor applications, including partial applications. */
  def constructorApp(
      e: Checked
  )(using Checker): Option[(Constant.Constructor, List[Checked])] =
    e match
      case Checked.Apps(Const(name, _), args) => find[Constant.Constructor](name).map((_, args))
      case _                                  => None

  /** Field indices start at zero and exclude the constructor's parameters. */
  def field(typeName: Name, index: Int, struct: Checked)(using Checker): Check[Option[Checked]] =
    // A string literal can hide a structure constructor.
    val written = struct match
      case Lit(Literal.Str(_)) => Literals.toConstructor(struct)
      case _                   => Right(struct)
    written.map: value =>
      constructorApp(value).flatMap: (ctor, args) =>
        if ctor.induct == typeName then args.lift(ctor.numParams + index) else None

  /** Iota reduction for a constructor `C` with rule `rhs`. Here `shared` consists of the
    * parameters, motives and minor premises. The indices locate the major premise and drop out of
    * the reduct.
    * {{{
    * rec shared indices (C params fields) extra  ↦  rhs shared fields extra
    * }}}
    */
  private def reduceRecursor(
      head: Const,
      rec: Constant.Recursor,
      args: List[Checked]
  )(using Checker): Check[Option[Expr]] =
    val numShared = rec.numParams + rec.numMotives + rec.numMinors
    val (beforeMajor, fromMajor) = args.splitAt(numShared + rec.numIndices)
    fromMajor match
      case major :: after if rec.sig.levelParams.length == head.levels.length =>
        asConstructor(rec, major).map: built =>
          for
            (ctor, ctorArgs) <- constructorApp(built)
            rule <- rec.rules.find(_.ctor == ctor.name)
            if ctorArgs.length >= rule.numFields
          yield atLevelsOf(head, rec, rule.rhs)
            .applyTo(beforeMajor.take(numShared))
            .applyTo(ctorArgs.takeRight(rule.numFields))
            .applyTo(after)
      case _ => Right(None)
  end reduceRecursor

  /** The major premise identifies the inductive type even for an auxiliary recursor. */
  def majorInductive(rec: Constant.Recursor): Option[Name] =
    @tailrec def go(tpe: Expr, binders: Int): Option[Name] = tpe match
      case Pi(_, domain, body) =>
        if binders > 0 then go(body, binders - 1)
        else
          domain.head match
            case Const(name, _) => Some(name)
            case _              => None
      case _ => None
    go(rec.sig.tpe, rec.numParams + rec.numMotives + rec.numMinors + rec.numIndices)

  private def asConstructor(rec: Constant.Recursor, major: Checked)(using Checker): Check[Checked] =
    val induct = majorInductive(rec)
    val byK = induct match
      case Some(name) if rec.k => constructorByK(name, rec.numParams, major)
      case _                   => Right(None)
    byK
      .flatMap(term => whnf(term.getOrElse(major)))
      .flatMap: reduced =>
        reduced match
          case Lit(_) => Literals.toConstructor(reduced)
          case _      =>
            induct match
              case Some(name) => constructorByEta(name, reduced).map(_.getOrElse(reduced))
              case None       => Right(reduced)

  /** The `k` flag identifies a proposition with one fieldless constructor. If the constructor
    * proves the same proposition as `major`, proof irrelevance permits substitution. For example,
    * `Eq.rec` can reduce on a variable `h : a = a` by treating it as `Eq.refl a`.
    */
  private def constructorByK(induct: Name, numParams: Int, major: Checked)(using
      Checker
  ): Check[Option[Checked]] =
    typeOf(major)
      .flatMap(whnf)
      .flatMap: tpe =>
        (tpe, find[Constant.Inductive](induct).flatMap(_.ctors.headOption)) match
          case (Checked.Apps(Const(`induct`, levels), args), Some(ctor)) =>
            // The constructor takes the parameters. Its result must also match the indices.
            val candidate =
              Checked.applied(Checked.declared(Const(ctor, levels)), args.take(numParams))
            typeOf(candidate).flatMap(isDefEq(tpe, _)).map(equal => Option.when(equal)(candidate))
          case _ => Right(None)

  /** Structure eta lets a recursor see `e` as the constructor applied to its projections. Restrict
    * this expansion to structures outside `Prop` to avoid extracting data from proofs.
    */
  private def constructorByEta(induct: Name, e: Checked)(using Checker): Check[Option[Checked]] =
    if constructorApp(e).isDefined then Right(None)
    else
      structureCtor(induct) match
        case None       => Right(None)
        case Some(ctor) =>
          typeOf(e)
            .flatMap(whnf)
            .flatMap:
              case tpe @ Checked.Apps(Const(`induct`, levels), args) =>
                isProposition(tpe).map: inProp =>
                  Option.unless(inProp):
                    val fields = (0 until ctor.numFields).map(Checked.projection(induct, _, e))
                    val ctorAtLevels = Checked.declared(Const(ctor.name, levels))
                    Checked.applied(ctorAtLevels, args.take(ctor.numParams) ++ fields)
              case _ => Right(None)

  /** Structure eta requires one constructor, no indices and no recursion. */
  def structureCtor(name: Name)(using Checker): Option[Constant.Constructor] =
    find[Constant.Inductive](name)
      .filter(ind => ind.numIndices == 0 && !ind.isRec && ind.ctors.sizeIs == 1)
      .flatMap(ind => find[Constant.Constructor](ind.ctors.head))
end Reduce
