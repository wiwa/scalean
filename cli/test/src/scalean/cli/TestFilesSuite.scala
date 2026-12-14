package scalean.cli

import java.nio.file.{Files, Path}

import scala.jdk.CollectionConverters.*
import scala.jdk.OptionConverters.*
import scala.util.Using

/** Mill sets `SCALEAN_TESTS` to the directory of bundled exports. */
class TestFilesSuite extends munit.FunSuite:
  private val root = sys.env.get("SCALEAN_TESTS").map(Path.of(_))

  private def files(group: String): List[Path] =
    root.toList.flatMap: dir =>
      Using.resource(Files.list(dir.resolve(group))): listed =>
        listed.iterator.asScala.filter(_.toString.endsWith(".ndjson")).toList.sorted

  test("the build says where the test files are, and there are some"):
    assert(root.isDefined, "SCALEAN_TESTS is not set")
    assert(files("good").nonEmpty && files("bad").nonEmpty)

  test("a missing file or a directory gives an input error without a verdict"):
    val dir = root.getOrElse(fail("SCALEAN_TESTS is not set"))
    for path <- List(dir, dir.resolve("missing.ndjson")) do
      assertEquals(Main.check(path, threads = 1), Left(s"cannot read the file $path"))

  test("the CLI distinguishes a missing argument from an unreadable input"):
    val java = ProcessHandle.current.info.command.toScala.getOrElse("java")
    val cli = List(java, "-cp", System.getProperty("java.class.path"), "scalean.cli.Main")
    def exitCode(args: String*): Int =
      val command = ProcessBuilder((cli ++ args)*)
      command.redirectError(ProcessBuilder.Redirect.DISCARD).start().waitFor()

    val dir = sys.env("SCALEAN_TESTS")
    assertEquals(exitCode(), 64)
    assertEquals(exitCode("-j", "0", dir), 64)
    assertEquals(exitCode(dir), 66)
    assertEquals(exitCode(Path.of(dir, "missing.ndjson").toString), 66)

  for
    (group, expected) <- List("good" -> Verdict.Accept.label, "bad" -> Verdict.Reject("").label)
    file <- files(group)
  do
    test(s"$group/${file.getFileName}: $expected"):
      assertEquals(Main.check(file, threads = 2).map(_.label), Right(expected))
end TestFilesSuite
