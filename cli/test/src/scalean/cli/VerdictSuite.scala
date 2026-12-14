package scalean.cli

import scalean.kernel.{Env, KernelError, Name}
import scalean.reader.ExportError

class VerdictSuite extends munit.FunSuite:
  test("exit codes follow the arena's protocol"):
    assertEquals(Verdict.Accept.exitCode, 0)
    assertEquals(Verdict.Reject("why").exitCode, 1)
    assertEquals(Verdict.Decline("why").exitCode, 2)

  test("a file is accepted only when all of it was added"):
    assertEquals(Verdict.of(Right(Env.empty)), Verdict.Accept)
    assertEquals(
      Verdict.of(Left(KernelError.UnknownConstant(Name("x")))),
      Verdict.Reject("the constant x is not declared")
    )
    assertEquals(
      Verdict.of(Left(ExportError.Malformed(3, "expected a string"))),
      Verdict.Reject("line 3: expected a string")
    )

  test("a file is declined for what scalean does not support or cannot decide"):
    assertEquals(Verdict.of(Left(KernelError.TooDeep)).exitCode, 2)
    assertEquals(Verdict.of(Left(ExportError.Unsupported(1, "this"))).exitCode, 2)
end VerdictSuite
