package scalean.kernel

private[kernel] object Decls:
  import Infer.{isProposition, requireSort, requireType}

  /** `stated` must be the snapshot immediately before `declaration`. */
  def check(stated: Stated, declaration: Decl): Check[Unit] =
    declaration match
      // The caller has already checked this record against the generated constant.
      case Decl.Quot(_)         => Right(())
      case Decl.Plain(constant) =>
        Checker.run(stated, constant.sig.levelParams)(requirePlain(constant))
      case Decl.Inductive(decl, inFile) =>
        for
          generated <- Checker.run(stated, decl.levelParams)(generatedAsStated(decl, inFile))
          after <- stated.declare(generated)
          // Check each signature in the full block with its own universe parameters.
          // A recursor may have an extra universe for the motive.
          _ <- Check.each(generated): constant =>
            Checker.run(after, constant.sig.levelParams)(Inductive.requireSound(constant))
        yield ()

  /** Later checks use the stated copies, so compare them with the generated constants. Binder names
    * may differ. Universe parameter names must agree.
    */
  private def generatedAsStated(
      decl: InductiveDecl,
      stated: List[Constant]
  )(using Checker): Check[List[Constant]] =
    Inductive
      .constants(decl)
      .flatMap: generated =>
        val byName = generated.map(c => c.name -> c).toMap
        val differing = stated.filterNot(c => byName.get(c.name).contains(c)).map(_.name)
        val unlisted = generated.map(_.name).diff(stated.map(_.name))
        (differing ++ unlisted).headOption match
          case Some(name) => Left(KernelError.NotAsGenerated(name))
          case None       => Right(generated)

  def requirePlain(constant: Constant.Plain)(using Checker): Check[Unit] =
    requireSignature(constant.sig).flatMap: tpe =>
      constant match
        case Constant.Axiom(_)                  => Check.ok
        case Constant.Definition(sig, value, _) => requireValue(sig, tpe, value)
        case Constant.Opaque(sig, value)        => requireValue(sig, tpe, value)
        case Constant.Theorem(sig, value)       =>
          isProposition(tpe).flatMap:
            case true  => requireValue(sig, tpe, value)
            case false => Left(theoremOfData(sig.name))

  def theoremOfData(name: Name): KernelError =
    KernelError.InvalidDeclaration(name, "the type of a theorem is not a proposition")

  private def requireWellFormed(sig: Signature): Check[Unit] =
    def invalid(reason: String) = Left(KernelError.InvalidDeclaration(sig.name, reason))
    if sig.levelParams.distinct.length != sig.levelParams.length then
      invalid("a universe parameter is repeated")
    else if sig.tpe.info.hasFVars then invalid("the type has free variables")
    else Check.ok

  private def requireClosed(name: Name, value: Expr): Check[Unit] =
    Check.require(
      !value.info.hasFVars,
      KernelError.InvalidDeclaration(name, "the value has free variables")
    )

  def requireSignature(sig: Signature)(using Checker): Check[Checked] =
    requireWellFormed(sig).flatMap(_ => requireSort(sig.tpe))

  private def requireValue(sig: Signature, tpe: Checked, value: Expr)(using Checker): Check[Unit] =
    requireClosed(sig.name, value).flatMap(_ => requireType(value, tpe)).map(_ => ())
end Decls
