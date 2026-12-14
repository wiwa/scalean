package scalean.kernel

/** A hierarchical name, such as `Nat.succ` or `_private.Init.Core.0.foo`.
  *
  * Cache the hash to avoid walking the prefix on every environment lookup.
  */
enum Name(hash: Int) derives CanEqual:
  case Anonymous extends Name(1)
  case Str(prefix: Name, part: String) extends Name(31 * prefix.hashCode + part.hashCode)
  case Num(prefix: Name, part: Long)
      extends Name(31 * prefix.hashCode + java.lang.Long.hashCode(part) + 1)

  override def hashCode: Int = hash

  def str(part: String): Name = Str(this, part)

  /** This name followed by the components of `that`. */
  def ++(that: Name): Name = that match
    case Anonymous         => this
    case Str(prefix, part) => Str(this ++ prefix, part)
    case Num(prefix, part) => Num(this ++ prefix, part)

  /** Appends `suffix` to a final string component or adds a new component after a numeric one. */
  def appendAfter(suffix: String): Name = this match
    case Str(prefix, part) => Str(prefix, part + suffix)
    case _                 => Str(this, suffix)

  /** Replace a matching prefix along component boundaries. */
  def replacePrefix(from: Name, to: Name): Name = this match
    case `from`            => to
    case Anonymous         => this
    case Str(prefix, part) => Str(prefix.replacePrefix(from, to), part)
    case Num(prefix, part) => Num(prefix.replacePrefix(from, to), part)

  override def toString: String = this match
    case Anonymous         => "[anonymous]"
    case Str(Anonymous, s) => s
    case Num(Anonymous, n) => n.toString
    case Str(prefix, s)    => s"$prefix.$s"
    case Num(prefix, n)    => s"$prefix.$n"
end Name

object Name:
  /** `Name("Nat", "succ")` constructs the two-component name `Nat.succ`. */
  def apply(parts: String*): Name = parts.foldLeft(Anonymous)(_.str(_))
