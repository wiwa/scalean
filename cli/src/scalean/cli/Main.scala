package scalean.cli

import java.io.{IOException, UncheckedIOException}
import java.nio.file.{Files, Path}
import java.util.concurrent.atomic.AtomicReference

import scala.annotation.tailrec
import scala.jdk.CollectionConverters.*
import scala.util.Using

import scalean.kernel.Env
import scalean.reader.{Ahead, ExportReader}

object Main:
  /** Reserve codes 0, 1 and 2 for the Arena verdicts. */
  private val usageError = 64
  private val inputError = 66
  private val internalError = 70

  // A JVM startup failure can have the same exit code as a rejection.
  private[scalean] val reportVerdict = "scalean.reportVerdict"
  private[scalean] def verdictLine(code: Int): String = s"scalean: verdict=$code"

  private final case class Request(file: Path, threads: Int)

  private def request(args: List[String]): Option[Request] =
    @tailrec def go(args: List[String], threads: Int): Option[Request] =
      args match
        case "-j" :: number :: rest =>
          number.toIntOption.filter(_ > 0) match
            case Some(n) => go(rest, n)
            case None    => None
        case file :: Nil => Some(Request(Path.of(file), threads))
        case _           => None
    go(args, Runtime.getRuntime.availableProcessors)

  def main(args: Array[String]): Unit =
    request(args.toList) match
      case Some(Request(file, threads)) =>
        // Quotient constants are compared on the calling thread, so it needs a deep stack too.
        onDeepStack(check(file, threads)) match
          case Some(Right(verdict)) =>
            for reason <- verdict.reason do
              System.err.println(s"scalean: ${verdict.label}: $reason")
            if java.lang.Boolean.getBoolean(reportVerdict) then
              println(verdictLine(verdict.exitCode))
            sys.exit(verdict.exitCode)
          case Some(Left(message)) =>
            System.err.println(s"scalean: $message")
            sys.exit(inputError)
          case None => sys.exit(internalError)
      case None =>
        System.err.println("usage: scalean [-j <threads>] <export-file>")
        sys.exit(usageError)

  /** JSON parsing took about 60% of the single-threaded reader's time. Two workers can keep the
    * thread resolving indices supplied with records.
    */
  private val parsingThreads = 2

  /** An I/O failure leaves us without a verdict. The reader treats invalid UTF-8 as malformed
    * input.
    */
  def check(file: Path, threads: Int): Either[String, Verdict] =
    try
      Using.resources(Files.newBufferedReader(file), Ahead(parsingThreads)): (reader, ahead) =>
        val lines = reader.lines().iterator().asScala
        val declarations = ExportReader.read(lines, Some(ahead))
        Right(Verdict.of(Env.empty.add(declarations, threads)))
    catch
      case _: IOException | _: UncheckedIOException => Left(s"cannot read the file $file")
      // Checker.run handles stack exhaustion in the kernel. Cover the surrounding reader code here.
      case _: StackOverflowError => Right(Verdict.Decline("the file is nested too deeply to read"))

  /** If the thread exits without publishing a result, `None` signals an internal failure. */
  private def onDeepStack[A](body: => A): Option[A] =
    val result = AtomicReference[Option[A]](None)
    Thread.ofPlatform
      .name("scalean-read")
      .stackSize(Env.stackBytes)
      .start(() => result.set(Some(body)))
      .join()
    result.get
end Main
