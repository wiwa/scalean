package scalean.conformance

import java.nio.file.{Files, Path}
import java.util.concurrent.{Executors, TimeUnit}

import scala.concurrent.duration.Duration
import scala.concurrent.{Await, ExecutionContext, Future}
import scala.jdk.CollectionConverters.*
import scala.jdk.OptionConverters.*
import scala.util.Using

import scalean.cli.Main as Cli

/** Run a fresh checker process per export. By default only an incorrect accept or reject fails the
  * run. Strict mode requires at least one test and an exact match for every verdict.
  */
object Main:
  private enum Outcome derives CanEqual:
    case Accept, Reject, Decline, Timeout
    case NoVerdict(exitCode: Int)

  private final case class Result(
      test: String,
      expected: Outcome,
      actual: Outcome,
      seconds: Double,
      note: String
  )

  def main(args: Array[String]): Unit =
    val (strict, positional) = args.toList match
      case "--strict" :: rest => (true, rest)
      case rest               => (false, rest)
    positional match
      case dir :: rest => report(run(Path.of(dir), filter = rest.headOption.getOrElse("")), strict)
      case Nil         =>
        System.err.println("usage: conformance [--strict] <tests-dir> [path-filter]")
        sys.exit(64)

  private val timeoutSeconds =
    sys.env.get("SCALEAN_TEST_TIMEOUT").flatMap(_.toIntOption).getOrElse(120)
  private val workers = sys.env.get("SCALEAN_TEST_WORKERS").flatMap(_.toIntOption).getOrElse(2)

  /** Each JVM gets a smaller heap allowance than the standalone CLI because checks overlap. */
  private val javaOptions = sys.env
    .getOrElse("SCALEAN_JAVA_OPTS", "-XX:+UseParallelGC -XX:MaxRAMPercentage=40")
    .split(' ')
    .filter(_.nonEmpty)
    .toList

  private val scaleanOptions =
    sys.env.getOrElse("SCALEAN_OPTS", "").split(' ').filter(_.nonEmpty).toList

  private def run(dir: Path, filter: String): List[Result] =
    val tests = for
      (group, expected) <- List("good" -> Outcome.Accept, "bad" -> Outcome.Reject)
      root = dir.resolve(group)
      if Files.isDirectory(root)
      file <- Using.resource(Files.walk(root))(_.iterator.asScala.toList.sorted)
      name = dir.relativize(file).toString
      if name.endsWith(".ndjson") && name.contains(filter)
    yield (name, file, expected)
    val pool = Executors.newFixedThreadPool(workers)
    given ExecutionContext = ExecutionContext.fromExecutor(pool)
    try
      val running = tests.map((name, file, expected) => Future(check(name, file, expected)))
      Await.result(Future.sequence(running), Duration.Inf)
    finally pool.shutdown()
  end run

  private def check(name: String, file: Path, expected: Outcome): Result =
    val java = ProcessHandle.current.info.command.toScala.getOrElse("java")
    val launch =
      List(s"-D${Cli.reportVerdict}=true", "-cp", System.getProperty("java.class.path"))
    val threads = (Runtime.getRuntime.availableProcessors / workers).max(1)
    val scalean = List("scalean.cli.Main", "-j", threads.toString) ::: scaleanOptions
    val command = java :: javaOptions ::: launch ::: scalean ::: List(file.toString)
    val log = Files.createTempFile("scalean", ".log")
    try
      val started = System.nanoTime
      val process =
        ProcessBuilder(command*).redirectErrorStream(true).redirectOutput(log.toFile).start()
      val finished = process.waitFor(timeoutSeconds, TimeUnit.SECONDS)
      if !finished then process.destroyForcibly().waitFor(): Unit
      val seconds = (System.nanoTime - started) / 1e9
      val code = process.exitValue
      val marker = Cli.verdictLine(code)
      val lines = Files.readAllLines(log).asScala
      val actual =
        if !finished then Outcome.Timeout
        else if !lines.contains(marker) then Outcome.NoVerdict(code)
        else
          code match
            case 0 => Outcome.Accept
            case 1 => Outcome.Reject
            case 2 => Outcome.Decline
            case _ => Outcome.NoVerdict(code)
      val note = lines.find(_ != marker).getOrElse("").take(300)
      Result(name, expected, actual, seconds, note)
    finally Files.delete(log)
    end try
  end check

  private def report(results: List[Result], strict: Boolean): Unit =
    val (passed, others) = results.partition(r => r.actual == r.expected)
    for r <- others.sortBy(r => (r.actual.toString, r.test)) do
      println(
        f"${r.actual}%-8s (expected ${r.expected.toString.toLowerCase}) ${r.test}  ${r.seconds}%.1fs  ${r.note}"
      )
    println()
    for (group, of) <- results.groupBy(_.test.split('/').take(2).mkString("/")).toList.sortBy(_._1)
    do println(f"$group%-22s ${of.count(r => r.actual == r.expected)}%3d / ${of.length}%3d")
    val wrong = others.count(r => r.actual == Outcome.Accept || r.actual == Outcome.Reject)
    println(
      f"${"total"}%-22s ${passed.length}%3d / ${results.length}%3d, with $wrong wrong verdicts"
    )
    println(
      f"slowest: ${results.sortBy(-_.seconds).take(3).map(r => f"${r.test} ${r.seconds}%.1fs").mkString(", ")}"
    )
    if results.isEmpty then System.err.println("conformance: no test files matched")
    val success = if strict then results.nonEmpty && others.isEmpty else wrong == 0
    sys.exit(if success then 0 else 1)
  end report
end Main
