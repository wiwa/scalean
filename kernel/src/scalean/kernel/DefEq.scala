package scalean.kernel

import scala.annotation.tailrec
import scala.collection.mutable

import Expr.*

/** Definitional equality of checked terms. */
private[kernel] object DefEq:
  import Check.{and, flatMapSome, or, orTry}
  import Infer.{isProposition, proofPlaces, typeOf}
  import Reduce.{
    Unfoldable,
    constructorApp,
    field,
    structureCtor,
    unfold,
    unfoldable,
    whnf,
    whnfCore
  }

  final class Known:
    /** Algorithmic equality can fail transitivity, so two cached pairs cannot justify a third. */
    private[DefEq] val equal = mutable.HashSet.empty[(Checked, Checked)]

    /** A failed shortcut for `f as` and `f bs` can be skipped on the next visit. Unfolding `f` may
      * still give equal results, for example if `f` ignores an argument.
      */
    private[DefEq] val argsDiffered = mutable.HashSet.empty[(Checked, Checked)]

  /** The order follows Lean because evaluation cost depends on which rule runs first. Proof
    * arguments are skipped under the conditions in [[sameArgsOf]].
    *
    * In an optional comparison, `Some(false)` settles inequality. A Boolean shortcut such as
    * [[reflectsTrue]] returns `false` to let the next rule try.
    */
  def isDefEq(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    compare(t, s).map: equal =>
      if equal then memo.equalities.equal.add((t, s)): Unit
      equal

  /** Compares intermediate reducts without caching each pair as a new query. */
  private def compare(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    quick(t, s).flatMap:
      case Some(equal) => Right(equal)
      case None        =>
        reflectsTrue(t, s).or:
          // If a and b are equal, comparing f a with f b can avoid expanding f on both sides.
          for
            tn <- whnfCore(t, cheapProj = true)
            sn <- whnfCore(s, cheapProj = true)
            afterReducing = if tn != t || sn != s then quick(tn, sn) else Right(None)
            decision <- afterReducing.orTry(proofIrrelevant(tn, sn))
            equal <- decision match
              case Some(value) => Right(value)
              case None        => lazyDelta(tn, sn)
          yield equal

  /** Try the terms as written before reducing either head. */
  private def quick(t: Checked, s: Checked)(using Checker): Check[Option[Boolean]] =
    val known = memo.equalities.equal
    if t == s || known((t, s)) || known((s, t)) then Right(Some(true))
    else
      (t, s) match
        case (Lam(_, _, _), Lam(_, _, _)) | (Pi(_, _, _), Pi(_, _, _)) =>
          sameBinders(t, s, Vector.empty).map(Some(_))
        case (Sort(u), Sort(v)) => Right(Some(u === v))
        case (Lit(a), Lit(b))   => Right(Some(a == b))
        case _                  => Right(None)

  /** After the domains agree, one fresh variable of the right-hand domain can stand for both
    * binders.
    */
  private def sameBinders(t: Expr, s: Expr, fvars: Vector[FVar])(using Checker): Check[Boolean] =
    def under(tDomain: Expr, tBody: Expr, name: Name, sDomain: Expr, sBody: Expr): Check[Boolean] =
      val domain = Checked.opened(sDomain, fvars)
      val sameDomain =
        if tDomain == sDomain then Right(true)
        else isDefEq(Checked.opened(tDomain, fvars), domain)
      sameDomain.and(sameBinders(tBody, sBody, fvars :+ fresh(name, domain)))
    (t, s) match
      case (Lam(_, d1, b1), Lam(name, d2, b2)) => under(d1, b1, name, d2, b2)
      case (Pi(_, d1, b1), Pi(name, d2, b2))   => under(d1, b1, name, d2, b2)
      case _ => isDefEq(Checked.opened(t, fvars), Checked.opened(s, fvars))

  /** Proofs by evaluation often compare a closed term with `Bool.true`. */
  private def reflectsTrue(t: Checked, s: Checked)(using checker: Checker): Check[Boolean] =
    def isTrue(e: Expr) = e match
      case Const(name, levels) => Literals.isTrue(name, levels)
      case _                   => false
    if (!t.info.hasFVars || checker.eager) && isTrue(s) then whnf(t).map(isTrue)
    else Right(false)

  /** Two proofs of the same proposition are definitionally equal. */
  private def proofIrrelevant(t: Checked, s: Checked)(using Checker): Check[Option[Boolean]] =
    typeOf(t).flatMap: tType =>
      isProposition(tType).flatMap:
        case true  => typeOf(s).flatMap(isDefEq(tType, _)).map(Some(_))
        case false => Right(None)

  private def sameArgs(as: List[Checked], bs: List[Checked])(using Checker): Check[Boolean] =
    if as.length != bs.length then Right(false)
    else Check.all(as.iterator.zip(bs.iterator))(isDefEq(_, _))

  /** Requires equal heads and well-typed applications. If every retained pair compares equal,
    * induction on binder order justifies the skipped pairs. Equal preceding arguments give the same
    * proposition at each proof position, so proof irrelevance gives equal proofs. This argument
    * also works when `lastFirst` reverses the order of comparison.
    */
  private def sameArgsOf(
      const: Constant,
      as: List[Checked],
      bs: List[Checked],
      lastFirst: Boolean = false
  )(using Checker): Check[Boolean] =
    proofPlaces(const).flatMap: proofs =>
      def compared(args: List[Checked]): List[Checked] =
        val kept =
          if proofs.isEmpty then args
          else args.zipWithIndex.collect { case (arg, place) if !proofs(place) => arg }
        if lastFirst then kept.reverse else kept
      if as.length != bs.length then Right(false)
      else sameArgs(compared(as), compared(bs))

  private enum Step derives CanEqual:
    case Unfolded(t: Checked, s: Checked)
    case Decided(equal: Boolean)
    case Stuck

  @tailrec private def lazyDelta(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    natOffset(t, s).orTry(natArithmetic(t, s)) match
      case Left(error)        => Left(error)
      case Right(Some(equal)) => Right(equal)
      case Right(None)        =>
        unfoldStep(t, s) match
          case Left(error)                  => Left(error)
          case Right(Step.Decided(equal))   => Right(equal)
          case Right(Step.Stuck)            => compareStuck(t, s)
          case Right(Step.Unfolded(t2, s2)) => lazyDelta(t2, s2)

  /** Try literal arithmetic before unfolding. As in Lean, terms with free variables require eager
    * mode for this equality shortcut. [[whnf]] can try arithmetic in either mode.
    */
  private def natArithmetic(t: Checked, s: Checked)(using
      checker: Checker
  ): Check[Option[Boolean]] =
    if (t.info.hasFVars || s.info.hasFVars) && !checker.eager then Right(None)
    else
      Literals
        .reduceNat(t)
        .flatMap:
          case Some(value) => compare(value, s).map(Some(_))
          case None        => Literals.reduceNat(s).flatMapSome(compare(t, _))

  /** Compares numbers given as literals or as `Nat.succ` applications by their predecessors. */
  private def natOffset(t: Checked, s: Checked)(using Checker): Check[Option[Boolean]] =
    def isZero(e: Expr) = Literals.natValue(e).map(_.contains(BigInt(0)))
    isZero(t)
      .and(isZero(s))
      .flatMap:
        case true  => Right(Some(true))
        case false =>
          Literals
            .pred(t)
            .flatMap:
              case Some(a) => Literals.pred(s).flatMapSome(compare(a, _))
              case None    => Right(None)

  /** Follow Lean's unfolding order. A projection can be unstuck by unfolding its structure before
    * the opposing definition is expanded. Equal arguments can avoid expanding either side when both
    * use the same definition.
    */
  private def unfoldStep(t: Checked, s: Checked)(using Checker): Check[Step] =
    def unfolded(e: Checked, definition: Unfoldable) =
      whnfCore(unfold(e, definition), cheapProj = true)

    def reducedProjection(e: Checked): Check[Option[Checked]] = e.head match
      case Proj(_, _, _) => whnfCore(e).map(reduced => Option.when(reduced != e)(reduced))
      case _             => Right(None)

    def next(t2: Checked, s2: Checked): Check[Step] =
      quick(t2, s2).map:
        case Some(equal) => Step.Decided(equal)
        case None        => Step.Unfolded(t2, s2)

    (unfoldable(t), unfoldable(s)) match
      case (None, None)     => Right(Step.Stuck)
      case (Some(dt), None) =>
        reducedProjection(s).flatMap:
          case Some(s2) => next(t, s2)
          case None     => unfolded(t, dt).flatMap(next(_, s))
      case (None, Some(ds)) =>
        reducedProjection(t).flatMap:
          case Some(t2) => next(t2, s)
          case None     => unfolded(s, ds).flatMap(next(t, _))
      case (Some(dt), Some(ds)) =>
        val order = dt.constant.unfoldPriority.compare(ds.constant.unfoldPriority)
        if order > 0 then unfolded(t, dt).flatMap(next(_, s))
        else if order < 0 then unfolded(s, ds).flatMap(next(t, _))
        else
          sameDefArgs(t, s, dt, ds).flatMap:
            case true  => Right(Step.Decided(true))
            case false =>
              unfolded(t, dt).flatMap(t2 => unfolded(s, ds).flatMap(next(t2, _)))
    end match
  end unfoldStep

  /** A failed argument comparison is memoized so unfolding does not repeat it. Lean tries this
    * shortcut only for applied definitions with a height.
    */
  private def sameDefArgs(
      t: Checked,
      s: Checked,
      dt: Unfoldable,
      ds: Unfoldable
  )(using Checker): Check[Boolean] =
    val hasHeight = dt.constant match
      case Constant.Definition(_, _, Hints.Regular(_)) => true
      case _                                           => false
    val bothApplied = (t, s) match
      case (App(_, _), App(_, _)) => true
      case _                      => false
    val worthTrying = dt.constant.name == ds.constant.name && hasHeight && bothApplied
    if !worthTrying || memo.equalities.argsDiffered((t, s)) then Right(false)
    else
      // Lean tries the last arguments first. The first mismatch determines the cost of failure.
      val (Checked.Apps(_, tArgs), Checked.Apps(_, sArgs)) = (t, s)
      val checked =
        if Level.same(dt.head.levels, ds.head.levels) then
          sameArgsOf(dt.constant, tArgs, sArgs, lastFirst = true)
        else Right(false)
      checked.map: equal =>
        if !equal then memo.equalities.argsDiffered += ((t, s))
        equal
  end sameDefArgs

  /** Once neither head can unfold, try the remaining rules in Lean's order. */
  private def compareStuck(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    sameAtom(t, s).or:
      // Reduce again, this time unfolding definitions under projections.
      whnfCore(t).flatMap: tn =>
        whnfCore(s).flatMap: sn =>
          if tn != t || sn != s then compare(tn, sn)
          else
            sameApplication(t, s)
              .or(eta(t, s))
              .or(eta(s, t))
              .or(etaStruct(t, s))
              .or(etaStruct(s, t))
              .or:
                stringExpansion(t, s)
                  .orTry(stringExpansion(s, t))
                  .flatMap:
                    case Some(equal) => Right(equal)
                    case None        => unitLike(t, s)

  private def sameAtom(t: Checked, s: Checked)(using Checker): Check[Boolean] = (t, s) match
    case (Const(a, us), Const(b, vs))                   => Right(a == b && Level.same(us, vs))
    case (FVar(a, _, _), FVar(b, _, _))                 => Right(a == b)
    case (Checked.Proj(a, i, x), Checked.Proj(b, j, y)) =>
      if a == b && i == j then sameProjection(a, i, x, y) else Right(false)
    case _ => Right(false)

  @tailrec private def sameProjection(
      typeName: Name,
      index: Int,
      x: Checked,
      y: Checked
  )(using Checker): Check[Boolean] =
    unfoldStep(x, y) match
      case Left(error)                  => Left(error)
      case Right(Step.Unfolded(x2, y2)) => sameProjection(typeName, index, x2, y2)
      case Right(Step.Decided(true))    => Right(true)
      // Structures found to differ may still agree in this field.
      case Right(Step.Decided(false) | Step.Stuck) =>
        for
          a <- field(typeName, index, x)
          b <- field(typeName, index, y)
          equal <- (a, b) match
            case (Some(af), Some(bf)) => compare(af, bf)
            case _                    => compare(x, y)
        yield equal

  private def sameApplication(t: Checked, s: Checked)(using Checker): Check[Boolean] = (t, s) match
    case (App(_, _), App(_, _)) =>
      val (Checked.Apps(tHead, tArgs), Checked.Apps(sHead, sArgs)) = (t, s)
      isDefEq(tHead, sHead).and:
        (tHead, sHead) match
          case (Const(a, _), Const(b, _)) if a == b =>
            constant(a).flatMap(sameArgsOf(_, tArgs, sArgs))
          case _ => sameArgs(tArgs, sArgs)
    case _ => Right(false)

  /** If only `t` is a lambda, compare it with the eta expansion `fun x => s x`. */
  private def eta(t: Checked, s: Checked)(using Checker): Check[Boolean] = (t, s) match
    case (Lam(_, _, _), Lam(_, _, _)) => Right(false)
    case (Lam(_, _, _), _)            =>
      typeOf(s)
        .flatMap(whnf(_))
        .flatMap:
          case Checked.Pi(name, domain, _) => isDefEq(t, Checked.etaExpansion(s, name, domain))
          case _                           => Right(false)
    case _ => Right(false)

  /** Structure eta compares the fields of the constructor application `s` with the projections of
    * `t` at the same type. For proofs, proof irrelevance already settles equality and projecting
    * data would be unsound.
    */
  private def etaStruct(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    constructorApp(s) match
      case Some((ctor, args))
          if args.length == ctor.numParams + ctor.numFields &&
            structureCtor(ctor.induct).isDefined =>
        typeOf(t).flatMap: tpe =>
          typeOf(s)
            .flatMap(isDefEq(tpe, _))
            .and(isProposition(tpe).map(!_))
            .and:
              Check.all(args.iterator.drop(ctor.numParams).zipWithIndex): (arg, i) =>
                isDefEq(Checked.projection(ctor.induct, i, t), arg)
      case _ => Right(false)

  /** Expand a string literal only when the other side already uses `String.ofList`. */
  private def stringExpansion(t: Checked, s: Checked)(using Checker): Check[Option[Boolean]] =
    (t, s) match
      case (Lit(Literal.Str(text)), App(Const(name, levels), _))
          if Literals.writesStrings(name, levels) =>
        Literals.stringConstructor(text).flatMap(whnf(_)).flatMap(compare(_, s)).map(Some(_))
      case _ => Right(None)

  /** Any two terms of a structure type without fields are equal, if their types are. */
  private def unitLike(t: Checked, s: Checked)(using Checker): Check[Boolean] =
    typeOf(t)
      .flatMap(whnf(_))
      .flatMap: tType =>
        tType.head match
          case Const(name, _) if structureCtor(name).exists(_.numFields == 0) =>
            typeOf(s).flatMap(compare(tType, _))
          case _ => Right(false)
end DefEq
