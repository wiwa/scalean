package scalean.kernel

import scala.annotation.tailrec
import scala.collection.immutable.HashMap

/** Constants available to a check, including the claims of earlier declarations whose checks are
  * still running. [[Env.add]] promotes the snapshot only after all checks pass.
  */
private[kernel] final class Stated private (
    constants: HashMap[Name, Constant],
    // The first quotient record introduces four constants. Track which records actually appeared.
    quotRecords: Set[Name]
):
  def get(name: Name): Option[Constant] = constants.get(name)

  def contains(name: Name): Boolean = constants.contains(name)

  /** Reject duplicate names both within `added` and across declarations. */
  def declare(added: Iterable[Constant]): Check[Stated] =
    @tailrec def go(
        sofar: HashMap[Name, Constant],
        rest: List[Constant]
    ): Check[Stated] =
      rest match
        case Nil                                            => Right(Stated(sofar, quotRecords))
        case constant :: _ if sofar.contains(constant.name) =>
          Left(KernelError.AlreadyDeclared(constant.name))
        case constant :: more => go(sofar.updated(constant.name, constant), more)
    go(constants, added.toList)

  /** Plain and inductive declarations are checked later on worker threads. */
  def stating(declaration: Decl): Check[Stated] =
    declaration match
      case Decl.Plain(constant)      => declare(List(constant))
      case Decl.Inductive(_, stated) => declare(stated)
      case Decl.Quot(record)         =>
        if quotRecords.isEmpty then Quot.declare(this).flatMap(_.recordQuot(record))
        else recordQuot(record)

  private def recordQuot(record: Constant.Quot): Check[Stated] =
    val name = record.name
    if quotRecords(name) then Left(KernelError.AlreadyDeclared(name))
    else if !get(name).contains(record) then Left(KernelError.NotAsGenerated(name))
    else Right(Stated(constants, quotRecords + name))

  /** At end of input, any quotient record requires a matching declaration of `Quot` itself. */
  def complete: Check[Unit] =
    if quotRecords.nonEmpty && !quotRecords(Quot.name) then
      Left(KernelError.UnknownConstant(Quot.name))
    else Right(())
end Stated

private[kernel] object Stated:
  val empty: Stated = Stated(HashMap.empty, Set.empty)
