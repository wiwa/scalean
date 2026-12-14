package scalean.kernel

import java.util.concurrent.{CompletableFuture, Executors, Future, Semaphore}

import scala.annotation.tailrec
import scala.collection.mutable

/** An environment in which every constant has passed checking. */
final class Env private (private[kernel] val stated: Stated):
  def get(name: Name): Option[Constant] = stated.get(name)

  def contains(name: Name): Boolean = stated.contains(name)

  /** Returns the first failure in input order, including failures from the declaration iterator. A
    * worker exception propagates to the caller without a verdict. Supply at least one thread.
    *
    * Workers can use earlier declarations while their checks are still running. An [[Env]] is
    * returned only after every check passes, including the final check for a missing `Quot`
    * declaration in `Stated.complete`.
    *
    * Lean's exporter writes dependencies first. Its checker can reorder declarations, while
    * con-leche rejects forward references. A detected forward reference causes a decline
    * ([[KernelError.ForwardRef]]). TODO(disagreement): revisit dependency ordering if we encounter
    * forward references in real exports.
    */
  def add[E](
      declarations: Iterator[Either[E, Decl]],
      threads: Int
  ): Either[E | KernelError, Env] =
    val checks = Env.Checks(threads)

    def remaining: Iterator[Decl] =
      declarations.takeWhile(_.isRight).flatMap(_.toOption)

    /** Together `prefix` and `later` must cover every declaration before the first input error.
      * Otherwise read-ahead can change a rejection into a decline.
      */
    def explained(prefix: Stated, later: => Iterator[Decl])(
        failure: (KernelError, Decl)
    ): KernelError = failure match
      case (error @ KernelError.UnknownConstant(name), failed) =>
        if failed.names.contains(name) then error // A declaration cannot assume itself.
        else if prefix.contains(name) || later.exists(_.supplies(name)) then
          KernelError.ForwardRef(name)
        else error
      case (error, _) => error

    @tailrec def go(prefix: Stated): Either[E | KernelError, Env] =
      def firstFailure(waiting: Boolean, later: => Iterator[Decl]) =
        checks.firstFailure(waiting).left.map(explained(prefix, later))
      firstFailure(waiting = false, remaining) match
        case Left(invalid)                      => Left(invalid)
        case Right(()) if !declarations.hasNext =>
          for
            _ <- firstFailure(waiting = true, Iterator.empty)
            _ <- prefix.complete
          yield Env(prefix)
        case Right(()) =>
          // Every queued declaration precedes any failure here.
          declarations.next() match
            // Nothing after an unreadable declaration counts as stated.
            case Left(unreadable) =>
              firstFailure(waiting = true, Iterator.empty) match
                case Left(earlier) => Left(earlier)
                case Right(())     => Left(unreadable)
            case Right(declaration) =>
              prefix.stating(declaration) match
                case Left(refused) =>
                  // The refused declaration left the iterator without entering `prefix`.
                  firstFailure(waiting = true, Iterator.single(declaration) ++ remaining) match
                    case Left(earlier) => Left(earlier)
                    case Right(())     =>
                      Left(explained(prefix, remaining)((refused, declaration)))
                case Right(after) =>
                  // Using `after` here would allow the declaration to assume itself.
                  checks.start(declaration)(() => Decls.check(prefix, declaration))
                  go(after)
      end match
    end go

    try go(stated)
    finally checks.close()
  end add
end Env

object Env:
  val empty: Env = Env(Stated.empty)

  /** The caller of [[Env.add]] also needs this stack when it checks quotient constants. */
  val stackBytes: Long = 1L << 30

  /** The pool can have at most `readAhead * threads` checks queued or running. */
  private val readAhead = 16

  /** The calling thread alone owns the queue. It consumes checks in input order, regardless of when
    * the workers complete.
    */
  private final class Checks(threads: Int):
    private val pool = Executors.newFixedThreadPool(threads, checkingThread(_))
    // Each unfinished check retains its snapshot of the environment.
    private val unfinished = Semaphore((readAhead.toLong * threads).min(Int.MaxValue).toInt)
    private val queue = mutable.Queue.empty[(Decl, Future[Check[Unit]])]

    def start(declaration: Decl)(check: () => Check[Unit]): Unit =
      unfinished.acquire()
      val running = CompletableFuture.supplyAsync(() => check(), pool)
      // By the time the caller gets the permit back, isDone must already be true.
      running.whenComplete((_, _) => unfinished.release()): Unit
      queue.enqueue((declaration, running))

    /** Poll the completed prefix, or drain in order with `waiting`. Stop at the first failure. */
    @tailrec def firstFailure(waiting: Boolean): Either[(KernelError, Decl), Unit] =
      if queue.isEmpty || (!waiting && !queue.head._2.isDone) then Right(())
      else
        val (declaration, check) = queue.dequeue()
        check.get match
          case Right(())   => firstFailure(waiting)
          case Left(error) => Left((error, declaration))

    def close(): Unit = pool.shutdownNow(): Unit
  end Checks

  /** Daemon workers let the CLI exit after a failure even if later checks are still running. */
  private def checkingThread(work: Runnable): Thread =
    Thread.ofPlatform.name("scalean-check").daemon(true).stackSize(stackBytes).unstarted(work)
end Env
