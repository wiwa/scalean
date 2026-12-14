package scalean.kernel

import scala.collection.mutable

import Expr.*

/** A literal abbreviates a term built from prelude constants, such as `Nat.succ Nat.zero` or
  * `String.ofList []`. Check the required declarations before expanding it. Arithmetic also assumes
  * that operations compute as in Lean's prelude (see [[arithmetic]]).
  */
private[kernel] object Literals:
  import Check.flatMapSome
  import Reduce.whnf

  // The enum factory widens the result to Expr. These constants need the name field of Const.
  private def const(name: String*): Const = new Const(Name(name*), Nil)
  private def lit(n: BigInt): Expr = Lit(Literal.Nat(n))
  private def function(domains: Expr*)(result: Expr): Expr =
    domains.foldRight(result)(Pi(Name("x"), _, _))
  private def typeAt(level: Level): Expr = Sort(Level.Succ(level))

  private val nat = const("Nat")
  private val zero = const("Nat", "zero")
  private val succ = const("Nat", "succ")
  private val bool = const("Bool")
  private val boolFalse = const("Bool", "false")
  private val boolTrue = const("Bool", "true")
  private val string = const("String")
  private val stringOfList = const("String", "ofList")
  private val char = const("Char")
  private val charOfNat = const("Char", "ofNat")
  private val (list, listNil, listCons) = (Name("List"), Name("List", "nil"), Name("List", "cons"))

  private def listOf(level: Level, element: Expr): Expr = App(Const(list, List(level)), element)
  private val chars = listOf(Level.Zero, char)
  private val nil = App(Const(listNil, List(Level.Zero)), char)
  private val cons = App(Const(listCons, List(Level.Zero)), char)

  private enum Part derives CanEqual:
    case Naturals

    case Booleans

    case Strings

    /** The operation's type is checked. Its computation is trusted (see [[arithmetic]]). */
    case Operation(name: Name, result: Const)

  private final case class Ask(name: Name, asInLean: Constant => Boolean)

  /** Prelude checks stay valid as the environment grows because names cannot be redeclared. */
  final class Known:
    private[Literals] val parts = mutable.HashSet.empty[Part]

  /** Decline a shortcut if a required declaration is missing or has the wrong shape. Lean reduces
    * by name. con-leche supplies `Nat` itself and declines unfamiliar string signatures.
    * TODO(disagreement): use the general rules where the prelude rule is only a shortcut.
    */
  private def require(part: Part)(using Checker): Check[Unit] =
    val known = memo.prelude.parts
    if known(part) then Check.ok
    else
      asks(part).find(ask => !stated.get(ask.name).exists(ask.asInLean)) match
        case Some(ask) => Left(KernelError.ForeignPrelude(ask.name))
        case None      =>
          known += part
          Check.ok

  /** Reject a literal with a missing dependency because its expansion would be ill typed. Lean
    * assigns it a type anyway. con-leche supplies `Nat` and declines strings with missing
    * dependencies. TODO(disagreement): revisit if Lean changes what literals denote.
    */
  private def requireForLiteral(part: Part)(using Checker): Check[Unit] =
    asks(part).find(ask => stated.get(ask.name).isEmpty) match
      case Some(ask) => Left(KernelError.UnknownConstant(ask.name))
      case None      => require(part)

  private def asks(part: Part): List[Ask] = part match
    case Part.Naturals => dataType(nat, zero -> nat, succ -> function(nat)(nat))
    case Part.Booleans => dataType(bool, boolFalse -> bool, boolTrue -> bool)
    case Part.Strings  =>
      asks(Part.Naturals) ++ List(
        typed(string, typeAt(Level.Zero)),
        typed(char, typeAt(Level.Zero)),
        typed(charOfNat, function(nat)(char)),
        typedAt(list)(u => function(typeAt(u))(typeAt(u))),
        // List.nil.{u} : {α : Type u} → List α
        typedAt(listNil)(u => Pi(Name("α"), typeAt(u), listOf(u, BVar(0)))),
        // List.cons.{u} : {α : Type u} → α → List α → List α
        typedAt(listCons): u =>
          Pi(Name("α"), typeAt(u), function(BVar(0), listOf(u, BVar(1)))(listOf(u, BVar(2)))),
        typed(stringOfList, function(chars)(string))
      )
    case Part.Operation(name, result) =>
      val ofResult = if result == nat then Nil else asks(Part.Booleans)
      asks(Part.Naturals) ++ ofResult :+ typed(new Const(name, Nil), function(nat, nat)(result))

  /** Match the signature structurally, with no universe parameters. */
  private def typed(constant: Const, tpe: Expr): Ask =
    Ask(constant.name, _.sig == Signature(constant.name, Nil, tpe))

  /** Allow any name for the single universe parameter in `tpe`. */
  private def typedAt(name: Name)(tpe: Level => Expr): Ask =
    Ask(
      name,
      _.sig match
        case Signature(_, List(u), declared) => declared == tpe(Level.Param(u))
        case _                               => false
    )

  /** Check the inductive declaration and constructor order. A definition with the signature of
    * `Nat.succ` could return zero on every input, contradicting literal reduction.
    */
  private def dataType(tpe: Const, ctors: (Const, Expr)*): List[Ask] =
    val ofType = Ask(
      tpe.name,
      {
        case declared: Constant.Inductive =>
          declared.sig == Signature(tpe.name, Nil, typeAt(Level.Zero))
          && declared.numParams == 0 && declared.numIndices == 0 && declared.numNested == 0
          && declared.all == List(tpe.name)
          && declared.ctors == ctors.toList.map((ctor, _) => ctor.name)
        case _ => false
      }
    )
    val ofCtors = ctors.toList.zipWithIndex.map:
      case ((ctor, ctorType), index) =>
        Ask(
          ctor.name,
          {
            case declared: Constant.Constructor =>
              declared.sig == Signature(ctor.name, Nil, ctorType)
              && declared.induct == tpe.name && declared.index == index
            case _ => false
          }
        )
    ofType :: ofCtors
  end dataType

  def natType(using Checker): Check[Checked] =
    requireForLiteral(Part.Naturals).map(_ => Checked.declared(nat))

  def stringType(using Checker): Check[Checked] =
    requireForLiteral(Part.Strings).map(_ => Checked.declared(string))

  /** Lean's default size limit for a numeral, in bytes. */
  private val maxBytes = 128L * 1024 * 1024

  /** Lean bounds exponents and left shifts of nonzero values by a 32-bit unsigned count. */
  private val maxCount = BigInt(0xffffffffL)

  /** Count bytes of the value. Lean counts machine words and con-leche uses 64-bit words. This
    * changes the estimate for powers and shifts near the limit (see `design.md`).
    * TODO(disagreement): compare the estimates when updating Lean's arithmetic rules.
    */
  private def bytes(n: BigInt): Long = (n.bitLength + 7) / 8

  def requireSize(n: BigInt): Check[Unit] =
    Check.require(bytes(n) <= maxBytes, KernelError.TooLarge("a number literal"))

  private def sized(n: BigInt): Check[Expr] = requireSize(n).map(_ => lit(n))

  /** Arithmetic also accepts the constructor `Nat.zero` as the literal 0. */
  def natValue(e: Expr)(using Checker): Check[Option[BigInt]] = e match
    case Lit(Literal.Nat(n)) => Right(Some(n))
    case `zero`              => require(Part.Naturals).map(_ => Some(BigInt(0)))
    case _                   => Right(None)

  /** A positive numeral and an explicit successor both expose a predecessor. */
  def pred(e: Checked)(using Checker): Check[Option[Checked]] = e match
    case Lit(Literal.Nat(n)) if n > 0 => Right(Some(Checked.number(n - 1)))
    case Checked.App(`succ`, of)      => require(Part.Naturals).map(_ => Some(of))
    case _                            => Right(None)

  /** Arithmetic checks the operations' types and trusts their definitions. With a redefined
    * operation, computing on literals can disagree with unfolding, allowing a proof of `False`.
    * Lean's standard prelude satisfies the assumption.
    *
    * Lean and nanoda also trust these operations. Lean4Lean and con-leche check definitions,
    * including some that vary by release. TODO(disagreement): check operation bodies and decline
    * unfamiliar definitions.
    */
  private val arithmetic: Map[String, (BigInt, BigInt) => Check[BigInt]] = Map(
    "add" -> ((a, b) => Right(a + b)),
    "sub" -> ((a, b) => Right((a - b).max(0))),
    "mul" -> ((a, b) => Right(a * b)),
    "div" -> ((a, b) => Right(if b == 0 then BigInt(0) else a / b)),
    "mod" -> ((a, b) => Right(if b == 0 then a else a % b)),
    "gcd" -> ((a, b) => Right(a.gcd(b))),
    "land" -> ((a, b) => Right(a & b)),
    "lor" -> ((a, b) => Right(a | b)),
    "xor" -> ((a, b) => Right(a ^ b)),
    "shiftRight" -> ((a, b) => Right(if b >= a.bitLength then BigInt(0) else a >> b.toInt)),
    "shiftLeft" -> { (a, b) =>
      if a == 0 then Right(BigInt(0))
      else if b > maxCount || bytes(a) + (b / 8).toLong + 1 > maxBytes then
        Left(KernelError.TooLarge("Nat.shiftLeft"))
      else Right(a << b.toInt)
    },
    "pow" -> { (a, b) =>
      if b > maxCount then Left(KernelError.TooLarge("Nat.pow"))
      else if b == 0 then Right(BigInt(1))
      else if a <= 1 then Right(a)
      else if bytes(a) > maxBytes / b.toLong then Left(KernelError.TooLarge("Nat.pow"))
      // `b` is now at most `maxBytes`, which fits an `Int`.
      else Right(a.pow(b.toInt))
    }
  )

  private val comparisons: Map[String, (BigInt, BigInt) => Boolean] =
    Map("beq" -> (_ == _), "ble" -> (_ <= _))

  private final case class Operation(part: Part, compute: (BigInt, BigInt) => Check[Expr]):
    def apply(a: BigInt, b: BigInt)(using Checker): Check[Expr] =
      require(part).flatMap(_ => compute(a, b))

  private val operations: Map[Name, Operation] =
    def named(operation: String, result: Const)(
        compute: (BigInt, BigInt) => Check[Expr]
    ): (Name, Operation) =
      val name = Name("Nat", operation)
      val part = Part.Operation(name, result)
      name -> Operation(part, compute)
    val onNumbers = arithmetic.map: (operation, compute) =>
      named(operation, nat)((a, b) => compute(a, b).flatMap(sized))
    val onTruth = comparisons.map: (operation, compare) =>
      named(operation, bool)((a, b) => Right(if compare(a, b) then boolTrue else boolFalse))
    onNumbers ++ onTruth

  /** Reduce a supported `Nat` operation when its operands evaluate to numerals. */
  def reduceNat(e: Checked)(using Checker): Check[Option[Checked]] = e match
    case Checked.App(`succ`, arg) =>
      whnf(arg)
        .flatMap(natValue)
        .flatMapSome: n =>
          require(Part.Naturals).flatMap(_ => sized(n + 1)).map(e.reducesTo)
    case Checked.App(Checked.App(Const(name, Nil), a), b) =>
      operations.get(name) match
        case Some(compute) =>
          whnf(a)
            .flatMap(natValue)
            .flatMap:
              case Some(x) =>
                whnf(b).flatMap(natValue).flatMapSome(y => compute(x, y).map(e.reducesTo))
              case None => Right(None)
        case None => Right(None)
    case _ => Right(None)

  /** The number `n` with its outermost constructor visible. */
  def natConstructor(n: BigInt)(using Checker): Check[Checked] =
    requireForLiteral(Part.Naturals).map: _ =>
      if n == 0 then Checked.declared(zero)
      else Checked.applied(Checked.declared(succ), List(Checked.number(n - 1)))

  /** Recognises the syntax of `Bool.true` without validating its declaration. */
  def isTrue(name: Name, levels: List[Level]): Boolean = name == boolTrue.name && levels.isEmpty

  def stringConstructor(s: String)(using Checker): Check[Checked] =
    requireForLiteral(Part.Strings).map(_ => writeString(s))

  private def writeString(s: String): Checked =
    // Part.Strings checks the domains for Checked.applied. In particular, Char.ofNat takes a Nat.
    val (ofNat, ofList) = (Checked.declared(charOfNat), Checked.declared(stringOfList))
    val (empty, prepend) = (Checked.declared(nil), Checked.declared(cons))
    val written = s.codePoints.toArray.foldRight(empty): (codePoint, rest) =>
      val character = Checked.applied(ofNat, List(Checked.number(codePoint)))
      Checked.applied(prepend, List(character, rest))
    Checked.applied(ofList, List(written))

  /** Recognises `String.ofList` by name. [[stringConstructor]] checks its signature. */
  def writesStrings(name: Name, levels: List[Level]): Boolean =
    name == stringOfList.name && levels.isEmpty

  /** Expose a literal's outer constructor for a projection or recursor. */
  def toConstructor(e: Checked)(using Checker): Check[Checked] = e match
    case Lit(Literal.Nat(n)) => natConstructor(n)
    case Lit(Literal.Str(s)) => stringConstructor(s).flatMap(whnf)
    case _                   => Right(e)
end Literals
