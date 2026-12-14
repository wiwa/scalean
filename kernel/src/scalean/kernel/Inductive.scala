package scalean.kernel

import scala.annotation.tailrec
import scala.collection.mutable

import Expr.*
import DefEq.isDefEq
import Infer.{check, requireSort, sortOf}
import Reduce.whnf

/** Checks declarations of inductive types and generates their recursors.
  *
  * Types and constructors in a mutual block share the first `numParams` arguments. The remaining
  * arguments are indices for a type and fields for a constructor.
  */
private[kernel] object Inductive:
  /** [[Nested.flatten]] translates nested occurrences into a mutual block. */
  def constants(decl: InductiveDecl)(using Checker): Check[List[Constant]] =
    if decl.types.isEmpty then invalid(Name.Anonymous, "the declaration has no types")
    else
      for
        _ <- requireUniformOccurrences(decl)
        flat <- Nested.flatten(decl)
        generated <- mutual(flat.decl, flat.numNested)
        restored <- flat.restore(generated)
      yield restored

  /** Validate generated types and type preservation of the recursor rules independently of
    * generation. All constants of the declaration must already be in scope.
    */
  def requireSound(generated: Constant)(using Checker): Check[Unit] = generated match
    case ctor: Constant.Constructor => requireSort(ctor.sig.tpe).map(_ => ())
    case rec: Constant.Recursor     => requireSort(rec.sig.tpe).flatMap(requireSoundRules(rec, _))
    case _                          => Check.ok

  private def requireSoundRules(rec: Constant.Recursor, recType: Checked)(using
      Checker
  ): Check[Unit] =
    val numShared = rec.numParams + rec.numMotives + rec.numMinors
    val binders = telescope(recType, atMost = numShared + rec.numIndices + 1).fvars
    if binders.length <= numShared + rec.numIndices then invalid(rec.name, "its type is too short")
    else
      val shared = binders.take(numShared)
      // The major premise gives the constructors' family and parameters, including for
      // auxiliary recursors whose parameters differ from the declaration's own.
      val Checked.Apps(majorHead, majorArgs) = Checked.typeOf(binders.last)
      majorHead match
        case Const(_, levels) =>
          Check.each(rec.rules)(requireSoundRule(rec, _, levels, shared, majorArgs))
        case _ => invalid(rec.name, "its major premise is not of an inductive type")
  end requireSoundRules

  private def requireSoundRule(
      rec: Constant.Recursor,
      rule: RecursorRule,
      levels: List[Level],
      shared: Vector[FVar],
      majorArgs: List[Checked]
  )(using Checker): Check[Unit] =
    val constructor = find[Constant.Constructor](rule.ctor).toRight(
      KernelError.InvalidInductive(
        rule.ctor,
        s"${rec.name} has a rule for it, and it is no constructor"
      )
    )
    for
      ctor <- constructor
      ctorParams = majorArgs.take(ctor.numParams)
      // A faulty rule could name a constructor with different parameters.
      applied <- check(Const(ctor.name, levels).applyTo(ctorParams))
      opened = telescope(applied.tpe)
      built = Const(ctor.name, levels).applyTo(ctorParams).applyTo(opened.fvars)
      // Even a generated left-hand side must be well typed before reduction.
      lhs <- check(
        Const(rec.name, rec.sig.levelParams.map(Level.Param(_)))
          .applyTo(shared)
          .applyTo(opened.rest.args.drop(ctor.numParams))
          .applyTo(List(built))
      )
      reduced <- whnf(lhs.term)
      rhs <- check(reduced)
      same <- isDefEq(rhs.tpe, lhs.tpe)
      _ <- Check.require(
        same,
        KernelError
          .InvalidInductive(rule.ctor, s"the rule of ${rec.name} for it does not preserve types")
      )
    yield ()
    end for
  end requireSoundRule

  private def invalid(name: Name, reason: String): Check[Nothing] =
    Left(KernelError.InvalidInductive(name, reason))

  /** Every occurrence of a declared type in a constructor signature must use the block's universe
    * parameters and term parameters. At depth `d`, the term parameters have indices `d - 1` down to
    * `d - numParams`. Check the original syntax before reduction can hide an occurrence.
    */
  private def requireUniformOccurrences(decl: InductiveDecl): Check[Unit] =
    val names = decl.types.map(_.name).toSet
    val levels = decl.levelParams.map(Level.Param(_))
    // The expected parameter indices depend on depth, so include it in the traversal key.
    val seen = mutable.HashSet.empty[Occurrence]
    def isParam(arg: Expr, position: Int, depth: Int) = arg match
      case BVar(index) => index == depth - 1 - position
      case _           => false
    def visit(e: Expr, depth: Int): Check[Unit] = e match
      // For I params indices, descending through App reaches the prefix I params.
      case Apps(Const(name, us), args) if names(name) && args.length <= decl.numParams =>
        val uniform = args.length == decl.numParams && us == levels
          && args.zipWithIndex.forall((arg, position) => isParam(arg, position, depth))
        if uniform then Check.ok
        else invalid(name, "it occurs without the parameters of its own declaration")
      case BVar(_) | FVar(_, _, _) | Sort(_) | Const(_, _) | Lit(_) => Check.ok
      case _ if !seen.add(Occurrence(e, depth))                     => Check.ok
      case App(fn, arg)             => visit(fn, depth).flatMap(_ => visit(arg, depth))
      case Lam(_, domain, body)     => visit(domain, depth).flatMap(_ => visit(body, depth + 1))
      case Pi(_, domain, body)      => visit(domain, depth).flatMap(_ => visit(body, depth + 1))
      case Let(_, tpe, value, body) =>
        for
          _ <- visit(tpe, depth)
          _ <- visit(value, depth)
          _ <- visit(body, depth + 1)
        yield ()
      case Proj(_, _, struct) => visit(struct, depth)
    Check.each(decl.types.iterator.flatMap(_.ctors))((_, ctorType) => visit(ctorType, 0))
  end requireUniformOccurrences

  /** Lean strips binder annotations such as `optParam`. Check that stripping preserves definitional
    * equality, since the export can supply its own definition for that name. Lean and con-leche
    * also reject `tests/bad/recursor-through-optparam.ndjson`.
    */
  private def local(name: Name, domain: Checked)(using Checker): Check[FVar] =
    @tailrec def bare(tpe: Checked): Check[Checked] =
      val inside = tpe match
        case Checked.App(Checked.App(Const(annotation, _), inner), _)
            if annotation == Name("optParam") || annotation == Name("autoParam") =>
          Some(inner)
        case Checked.App(Const(annotation, _), inner)
            if annotation == Name("outParam") || annotation == Name("semiOutParam") =>
          Some(inner)
        case _ => None
      inside match
        case Some(inner) =>
          isDefEq(tpe, inner) match
            case Right(true)  => bare(inner)
            case Right(false) => Right(tpe)
            case Left(error)  => Left(error)
        case None => Right(tpe)
    end bare
    bare(domain).map(fresh(name, _))
  end local

  /** Reduce at each binder to expose Pi types hidden behind definitions. */
  private def openPis(tpe: Checked)(using Checker): Check[(fvars: Vector[FVar], result: Checked)] =
    @tailrec def go(
        tpe: Checked,
        fvars: Vector[FVar]
    ): Check[(fvars: Vector[FVar], result: Checked)] =
      whnf(tpe) match
        case Right(Checked.Pi(name, domain, body)) =>
          local(name, domain) match
            case Right(fvar) => go(Checked.opened(body, fvar), fvars :+ fvar)
            case Left(error) => Left(error)
        case Right(result) => Right((fvars, result))
        case Left(error)   => Left(error)
    go(tpe, Vector.empty)

  /** For a family `I`, `major` has type `I params indices` at the block's universe parameters. */
  private final case class Family(
      name: Name,
      const: Expr,
      indices: Vector[FVar],
      major: FVar,
      recName: Name
  )

  /** A recursive field of type `args... → I params indices`, with `I` at position `family`. */
  private final case class RecField(
      field: FVar,
      args: Vector[FVar],
      family: Int,
      indices: List[Expr]
  )

  /** `built` is the constructor applied to the block's parameters and its opened fields. */
  private final case class Ctor(
      family: Int,
      index: Int,
      name: Name,
      tpe: Expr,
      fields: Vector[FVar],
      recFields: List[RecField],
      indices: List[Expr],
      built: Expr
  )

  /** The last `numNested` types of the flattened block represent nested occurrences. */
  private def mutual(decl: InductiveDecl, numNested: Int)(using Checker): Check[List[Constant]] =
    openTypes(decl, numNested).flatMap: block =>
      val types = block.typeConstants
      extending(types):
        val constructors =
          for
            (tpe, family) <- decl.types.iterator.zipWithIndex
            ((name, ctorType), index) <- tpe.ctors.iterator.zipWithIndex
          yield (family, index, name, ctorType)
        for
          ctors <- Check.traverse(constructors)(block.openCtor(_, _, _, _))
          ctorConstants = ctors.map(block.ctorConstant)
          recursors <- extending(ctorConstants)(block.recursors(ctors))
        yield types ++ ctorConstants ++ recursors

  private type OpenedType = (params: Vector[FVar], indices: Vector[FVar], level: Level)

  /** The first type fixes the parameters and universe shared by the whole block. */
  private def openTypes(decl: InductiveDecl, numNested: Int)(using Checker): Check[Block] =
    /** Reuse the first family's free variables so dependent parameter types can be compared. */
    def open(tpe: InductiveType, shared: Option[Vector[FVar]]): Check[OpenedType] =
      def parameter(name: Name, domain: Checked, position: Int): Check[FVar] =
        val param = shared match
          case Some(firstParams) => Right(firstParams(position))
          case None              => local(name, domain)
        param.flatMap: variable =>
          isDefEq(domain, Checked.typeOf(variable)).flatMap: equal =>
            if equal then Right(variable)
            else invalid(tpe.name, "its parameters differ from those of the first type")

      @tailrec def go(e: Checked, params: Vector[FVar], indices: Vector[FVar]): Check[OpenedType] =
        whnf(e) match
          case Right(Checked.Pi(name, domain, body)) if params.length < decl.numParams =>
            parameter(name, domain, params.length) match
              case Right(param) => go(Checked.opened(body, param), params :+ param, indices)
              case Left(error)  => Left(error)
          case Right(Checked.Pi(name, domain, body)) =>
            local(name, domain) match
              case Right(index) => go(Checked.opened(body, index), params, indices :+ index)
              case Left(error)  => Left(error)
          case Right(Sort(level)) if params.length == decl.numParams =>
            Right((params, indices, level))
          case Right(Sort(_)) =>
            invalid(tpe.name, "its type has fewer arguments than the declaration has parameters")
          case Right(other) => Left(KernelError.NotASort(tpe.tpe, other))
          case Left(error)  => Left(error)
      Decls
        .requireSignature(Signature(tpe.name, decl.levelParams, tpe.tpe))
        .flatMap: checkedType =>
          // Lean reserves `I.rec` even for an auxiliary type whose recursor gets another name.
          val recName = tpe.name.str("rec")
          if stated.contains(recName) then Left(KernelError.AlreadyDeclared(recName))
          else go(checkedType, Vector.empty, Vector.empty)
    end open

    open(decl.types.head, shared = None).flatMap: first =>
      Check
        .traverse(decl.types.tail): tpe =>
          open(tpe, shared = Some(first.params)).flatMap: opened =>
            if opened.level === first.level then Right(opened)
            else invalid(tpe.name, "it is not in the same universe as the first type")
        .map(others => buildBlock(decl, numNested, first, others))
  end openTypes

  private def buildBlock(
      decl: InductiveDecl,
      numNested: Int,
      first: OpenedType,
      others: List[OpenedType]
  )(using Checker): Block =
    val params = first.params

    val levels = decl.levelParams.map(Level.Param(_))
    val numDeclared = decl.types.length - numNested
    val families = decl.types
      .zip(first :: others)
      .zipWithIndex
      .map:
        case ((tpe, opened), position) =>
          val const = Const(tpe.name, levels)
          // The recursor of an auxiliary type is named after the first type of the declaration.
          val recName =
            if position < numDeclared then tpe.name.str("rec")
            else decl.types.head.name.str(s"rec_${position - numDeclared + 1}")
          val major = placeholder(Name("t"), const.applyTo(params).applyTo(opened.indices))
          Family(tpe.name, const, opened.indices, major, recName)
    Block(decl, numNested, params, first.level, families.toVector)
  end buildBlock

  /** The type signatures have passed. All families share the same parameter variables. */
  private final class Block(
      decl: InductiveDecl,
      numNested: Int,
      params: Vector[FVar],
      level: Level,
      families: Vector[Family]
  ):
    private val levels = decl.levelParams.map(Level.Param(_))

    /** Only the original families appear in the exported `all` field. */
    private val declared = families.dropRight(numNested).map(_.name).toList

    private def occursIn(e: Expr): Boolean = e.exists:
      case Const(name, _) => families.exists(_.name == name)
      case _              => false

    /** Recognise `I params indices`. An index may not mention any family in this block. */
    private def target(e: Expr): Option[(family: Int, indices: List[Expr])] =
      val family = families.indexWhere(_.const == e.head)
      val (itsParams, itsIndices) = e.args.splitAt(decl.numParams)
      Option.when(
        // Sequence equality compares the List of arguments with the Vector of parameters.
        family >= 0 && itsParams == params
          && itsIndices.length == families(family).indices.length
          && !itsIndices.exists(occursIn)
      )((family, itsIndices))

    def typeConstants: List[Constant] =
      def domains(tpe: Expr): List[Expr] = tpe match
        case Pi(_, domain, body) => domain :: domains(body)
        case _                   => Nil
      val fieldTypes = decl.types.flatMap(_.ctors.flatMap((_, ctorType) => domains(ctorType)))
      val isRec = fieldTypes.exists(occursIn)
      val isReflexive = fieldTypes.exists(domain => domain.isInstanceOf[Pi] && occursIn(domain))
      for (tpe, family) <- decl.types.zip(families)
      yield Constant.Inductive(
        sig = Signature(tpe.name, decl.levelParams, tpe.tpe),
        numParams = decl.numParams,
        numIndices = family.indices.length,
        all = declared,
        ctors = tpe.ctors.map((name, _) => name),
        numNested = numNested,
        isRec = isRec,
        isReflexive = isReflexive
      )
    end typeConstants

    /** A constructor must return its own family at the block's parameters. Each field must satisfy
      * strict positivity and, outside `Prop`, fit in the family's universe.
      */
    def openCtor(family: Int, index: Int, name: Name, tpe: Expr)(using Checker): Check[Ctor] =
      def openField(fieldName: Name, domain: Checked, position: Int): Check[FVar] =
        val fits = if level.isZero then Right(true) else sortOf(domain).map(_ <= level)
        fits.flatMap:
          case true  => requirePositive(name, domain).flatMap(_ => local(fieldName, domain))
          case false =>
            invalid(name, s"the universe of field ${position + 1} is too large for the type")

      // Lean requires the constructor binders to be visible before reduction.
      @tailrec def open(
          tpe: Checked,
          position: Int,
          fields: Vector[FVar]
      ): Check[(Vector[FVar], Expr)] =
        tpe match
          case Checked.Pi(_, domain, body) if position < decl.numParams =>
            isDefEq(domain, Checked.typeOf(params(position))) match
              case Right(true) => open(Checked.opened(body, params(position)), position + 1, fields)
              case Right(false) => invalid(name, s"argument ${position + 1} is not the parameter")
              case Left(error)  => Left(error)
          case Checked.Pi(fieldName, domain, body) =>
            openField(fieldName, domain, fields.length) match
              case Right(field) => open(Checked.opened(body, field), position + 1, fields :+ field)
              case Left(error)  => Left(error)
          case result => Right((fields, result))

      Decls
        .requireSignature(Signature(name, decl.levelParams, tpe))
        .flatMap(open(_, 0, Vector.empty))
        .flatMap: (fields, result) =>
          target(result) match
            case Some((`family`, itsIndices)) =>
              val built = Const(name, levels).applyTo(params).applyTo(fields)
              Check
                .traverse(fields)(recField)
                .map: recursive =>
                  Ctor(family, index, name, tpe, fields, recursive.flatten, itsIndices, built)
            case _ => invalid(name, s"it does not construct a ${families(family).name}")
    end openCtor

    def ctorConstant(ctor: Ctor): Constant =
      Constant.Constructor(
        sig = Signature(ctor.name, decl.levelParams, ctor.tpe),
        induct = families(ctor.family).name,
        index = ctor.index,
        numParams = decl.numParams,
        numFields = ctor.fields.length
      )

    /** In a recursive field `A₁ → … → Aₙ → I params indices`, no domain or index may mention a
      * family in the block. A field of type `I → False`, for example, would let a value consume
      * itself.
      */
    private def requirePositive(ctor: Name, fieldType: Checked)(using Checker): Check[Unit] =
      whnf(fieldType).flatMap:
        case tpe if !occursIn(tpe)          => Check.ok
        case Checked.Pi(name, domain, body) =>
          if occursIn(domain) then
            invalid(ctor, "a type being declared occurs to the left of an arrow in a field")
          else
            local(name, domain).flatMap(fvar => requirePositive(ctor, Checked.opened(body, fvar)))
        case tpe if target(tpe).isDefined => Check.ok
        case _ => invalid(ctor, "a type being declared occurs in a field in an invalid position")

    private def recField(field: FVar)(using Checker): Check[Option[RecField]] =
      openPis(Checked.typeOf(field)).map: (args, result) =>
        target(result).map(found => RecField(field, args, found.family, found.indices))

    /** A family that can live in `Prop` usually eliminates only into `Prop`. A single family can
      * also eliminate into data if it has no constructors, or just one whose fields are proofs or
      * fixed by the indices. In either case, elimination cannot reveal a choice of proof.
      */
    private def eliminatesOnlyToProp(ctors: List[Ctor])(using Checker): Check[Boolean] =
      // A universe parameter can be instantiated at zero.
      if level.isNonZero then Right(false)
      else if families.length > 1 then Right(true)
      else
        ctors match
          case Nil        => Right(false)
          case List(ctor) =>
            Check
              .all(ctor.fields): field =>
                sortOf(Checked.typeOf(field)).map(_.isZero || ctor.indices.contains(field))
              .map(!_)
          case _ => Right(true)

    /** Match Lean's choice of name. The stated recursor is compared up to binder names, and
      * universe parameter names are part of that comparison.
      */
    private def motiveLevelParam: Name =
      @tailrec def go(i: Int): Name =
        val candidate = Name(if i == 0 then "u" else s"u_$i")
        if decl.levelParams.contains(candidate) then go(i + 1) else candidate
      go(0)

    /** For each family `I`, generate a recursor of the following type.
      * {{{
      * I.rec : (params) → (motives) → (minors) → (indices) → (t : I params indices) → motive indices t
      * }}}
      * Each family contributes a motive specifying the result type for each value. Each constructor
      * contributes a minor premise that builds the result from its fields and one induction
      * hypothesis per recursive field.
      */
    def recursors(ctors: List[Ctor])(using Checker): Check[List[Constant]] =
      eliminatesOnlyToProp(ctors).map(onlyProofs => buildRecursors(ctors, large = !onlyProofs))

    private def buildRecursors(ctors: List[Ctor], large: Boolean)(using Checker): List[Constant] =
      val motiveParam = motiveLevelParam
      val recParams = if large then motiveParam :: decl.levelParams else decl.levelParams
      val recLevels = recParams.map(Level.Param(_))
      val motiveSort = Sort(if large then Level.Param(motiveParam) else Level.Zero)

      val motives = families.map: family =>
        placeholder(Name("motive"), Expr.pis(family.indices :+ family.major, motiveSort))

      def goal(family: Int, indices: Iterable[Expr], value: Expr): Expr =
        App(motives(family).applyTo(indices), value)

      def hypotheses(ctor: Ctor): List[FVar] = ctor.recFields.map: rec =>
        val value = rec.field.applyTo(rec.args)
        placeholder(Name("ih"), Expr.pis(rec.args, goal(rec.family, rec.indices, value)))

      val minors = ctors.map: ctor =>
        val premise = Expr.pis(
          ctor.fields ++ hypotheses(ctor),
          goal(ctor.family, ctor.indices, ctor.built)
        )
        placeholder(ctor.name, premise)
      val shared = params ++ motives ++ minors

      def rule(ctor: Ctor, minor: FVar): RecursorRule =
        val recursed = ctor.recFields.map: rec =>
          val onField = Const(families(rec.family).recName, recLevels)
            .applyTo(shared)
            .applyTo(rec.indices)
            .applyTo(List(rec.field.applyTo(rec.args)))
          Expr.lams(rec.args, onField)
        val rhs = Expr.lams(shared ++ ctor.fields, minor.applyTo(ctor.fields).applyTo(recursed))
        RecursorRule(ctor.name, ctor.fields.length, rhs)

      // With no fields to recover, the K rule needs only a check of the constructor's indices.
      val oneCtorWithoutFields = ctors match
        case List(only) => only.fields.isEmpty
        case _          => false
      val k = families.length == 1 && level.isZero && oneCtorWithoutFields
      for (family, position) <- families.toList.zipWithIndex
      yield
        val tpe = Expr.pis(
          shared ++ family.indices :+ family.major,
          goal(position, family.indices, family.major)
        )
        val rules = ctors
          .zip(minors)
          .collect:
            case (ctor, minor) if ctor.family == position => rule(ctor, minor)
        Constant.Recursor(
          sig = Signature(family.recName, recParams, tpe),
          all = declared,
          numParams = decl.numParams,
          numIndices = family.indices.length,
          numMotives = families.length,
          numMinors = minors.length,
          rules = rules,
          k = k
        )
      end for
    end buildRecursors
  end Block
end Inductive
