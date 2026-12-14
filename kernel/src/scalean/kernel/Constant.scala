package scalean.kernel

final case class Signature(name: Name, levelParams: List[Name], tpe: Expr) derives CanEqual

/** Definitional equality unfolds taller `Regular` definitions first. Heights guide the search and
  * supply no evidence of equality.
  */
enum Hints derives CanEqual:
  case Opaque
  case Abbrev
  case Regular(height: Long)

enum QuotKind derives CanEqual:
  case Type, Ctor, Lift, Ind

/** When the major premise starts with `ctor`, the recursor applies `rhs` to the parameters,
  * motives, minor premises and `numFields` constructor fields, in that order.
  */
final case class RecursorRule(ctor: Name, numFields: Int, rhs: Expr) derives CanEqual

/** A constant of the environment. */
enum Constant derives CanEqual:
  case Axiom(sig: Signature)
  case Definition(sig: Signature, value: Expr, hints: Hints)
  case Theorem(sig: Signature, value: Expr)
  case Opaque(sig: Signature, value: Expr)
  case Quot(sig: Signature, kind: QuotKind)

  /** `all` lists the types in the original mutual block. `numNested` counts the auxiliary types
    * introduced while checking nested occurrences.
    */
  case Inductive(
      sig: Signature,
      numParams: Int,
      numIndices: Int,
      all: List[Name],
      ctors: List[Name],
      numNested: Int,
      isRec: Boolean,
      isReflexive: Boolean
  )

  /** The `index`-th constructor of `induct`. */
  case Constructor(sig: Signature, induct: Name, index: Int, numParams: Int, numFields: Int)

  /** With `k`, the recursor can treat a proof as the sole constructor when their types agree. */
  case Recursor(
      sig: Signature,
      all: List[Name],
      numParams: Int,
      numIndices: Int,
      numMotives: Int,
      numMinors: Int,
      rules: List[RecursorRule],
      k: Boolean
  )

  def sig: Signature

  def name: Name = sig.name

  /** Supply one level per universe parameter. `zip` silently drops unmatched entries. */
  private[kernel] def at(levels: List[Level])(e: Expr): Expr =
    if !e.info.hasLevelParams then e
    else e.instantiateLevels(sig.levelParams.zip(levels).toMap)

  /** The type of this constant at the universe levels `levels`, one for each parameter. */
  private[kernel] def typeAt(levels: List[Level]): Expr = at(levels)(sig.tpe)

  /** Higher priorities unfold first. Theorems and definitions marked opaque have lowest priority.
    */
  private[kernel] def unfoldPriority: Long = this match
    case Definition(_, _, Hints.Abbrev)          => Long.MaxValue
    case Definition(_, _, Hints.Regular(height)) => height
    case _                                       => -1

  /** An opaque constant has a checked body that definitional equality cannot unfold. */
  private[kernel] def unfolding: Option[Expr] = this match
    case Definition(_, value, _) => Some(value)
    case Theorem(_, value)       => Some(value)
    case _                       => None
end Constant

object Constant:
  /** Constants checked directly from their declarations. */
  type Plain = Axiom | Definition | Theorem | Opaque
