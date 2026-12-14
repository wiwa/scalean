package scalean.cli

import scalean.kernel.{Env, KernelError}
import scalean.reader.ExportError

/** The Lean Kernel Arena assigns these exit codes to verdicts on a single export file. */
enum Verdict(val exitCode: Int, val label: String, val reason: Option[String]) derives CanEqual:
  case Accept extends Verdict(0, "accept", None)

  case Reject(why: String) extends Verdict(1, "reject", Some(why))

  /** An unsupported feature or a resource limit left the validity of the file undecided. */
  case Decline(why: String) extends Verdict(2, "decline", Some(why))

object Verdict:
  def of(added: Either[ExportError | KernelError, Env]): Verdict = added match
    case Right(_)                                  => Accept
    case Left(ExportError.Malformed(line, reason)) => Reject(s"line $line: $reason")
    case Left(ExportError.Unsupported(line, what)) => Decline(s"line $line: $what is not supported")
    case Left(error: KernelError)                  =>
      if error.isInvalid then Reject(describe(error)) else Decline(describe(error))

  /** Bound the diagnostic length even for a single very large literal. */
  private val maxMessageLength = 2000

  private def describe(error: KernelError): String =
    import KernelError.*
    val sentence = error match
      case AlreadyDeclared(name)    => s"$name is declared twice"
      case NotAsGenerated(name)     => s"$name is not what the kernel generates under that name"
      case UnknownConstant(name)    => s"the constant $name is not declared"
      case LooseBoundVariable(term) => s"a bound variable is used outside its binder: $term"
      case NotASort(term, tpe)      => s"$term is not a type: its type is $tpe"
      case NotAFunction(arg, tpe)   =>
        s"$arg is given as an argument to a term of type $tpe, which is not a function type"
      case TypeMismatch(term, expected, actual) =>
        s"$term has type $actual, where $expected is expected"
      case WrongLevelCount(constant, expected, actual) =>
        s"$constant takes $expected universe levels and is given $actual"
      case UndeclaredLevelParam(level) =>
        s"the universe level $level has a parameter that the declaration does not"
      case InvalidProjection(term, reason)  => s"the projection $term is not valid: $reason"
      case InvalidDeclaration(name, reason) => s"$name is not valid: $reason"
      case InvalidInductive(name, reason)   => s"$name is not valid: $reason"
      case TooLarge(what)                   => s"$what is too large to compute"
      case TooDeep                          => "a term is nested too deeply"
      case ForeignPrelude(name)             =>
        s"a rule for literals needs $name, which is not declared as in Lean's prelude"
      case ForwardRef(name) => s"$name is used before the declaration that states it"
    sentence.take(maxMessageLength)
  end describe
end Verdict
