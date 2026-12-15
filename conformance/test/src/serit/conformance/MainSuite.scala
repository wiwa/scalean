package serit.conformance

import scala.jdk.OptionConverters.*
import scala.util.Using

class MainSuite extends munit.FunSuite:
  private def run(filter: String, options: String, threads: Int = 1): (code: Int, report: String) =
    val java = ProcessHandle.current.info.command.toScala.getOrElse("java")
    val command = ProcessBuilder(
      java,
      "-cp",
      System.getProperty("java.class.path"),
      "serit.conformance.Main",
      "--strict",
      sys.env("SERIT_TESTS"),
      filter
    )
    val env = command.environment()
    env.put("SERIT_JAVA_OPTS", options)
    env.put("SERIT_OPTS", s"-j $threads")
    env.put("SERIT_TEST_TIMEOUT", "20")
    env.put("SERIT_TEST_WORKERS", "2")
    val process = command.redirectErrorStream(true).start()
    val report = Using.resource(process.getInputStream)(_.readAllBytes())
    (process.waitFor(), String(report))
  end run

  test("strict mode recognises actual accept and reject verdicts"):
    val result = run("quot-", "-Xmx256m")
    assertEquals(result.code, 0, result.report)

  test("a large worker limit cannot block the first check"):
    val result = run("good/quot-mk-first.ndjson", "-Xmx256m", threads = Int.MaxValue)
    assertEquals(result.code, 0, result.report)

  test("strict mode fails if the filter selects no files"):
    val result = run("no-such-export.ndjson", "-Xmx256m")
    assertEquals(result.code, 1, result.report)
    assert(result.report.contains("no test files matched"), result.report)

  test("an unrecognised JVM option cannot pass a negative test"):
    val result = run("bad/quot-duplicate.ndjson", "-XX:SeritInvalidOption")
    assertEquals(result.code, 1, result.report)
    assert(result.report.contains("NoVerdict(1)"), result.report)

  test("printing the JVM version cannot pass a positive test"):
    val result = run("good/quot-mk-first.ndjson", "-version")
    assertEquals(result.code, 1, result.report)
    assert(result.report.contains("NoVerdict(0)"), result.report)
end MainSuite
