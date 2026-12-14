package scalean.kernel

import Expr.{const as _, *}
import Fixture.*

class InferSuite extends munit.FunSuite:
  /** Compare the inferred type with `expected` by definitional equality. */
  private def hasType(e: Expr, expected: Expr): Boolean =
    val result = run:
      for
        term <- Infer.check(e)
        tpe <- Fixture.checked(expected)
        equal <- DefEq.isDefEq(term.tpe, tpe)
      yield equal
    result == Right(true)

  private def error(e: Expr): Option[KernelError] = run(Fixture.checkedType(e)).left.toOption

  private def added(declarations: Decl*): Option[KernelError] =
    env.add(declarations.iterator.map(Right(_)), threads = 1).left.toOption

  private def axiom(name: String, tpe: Expr): Decl =
    Decl.Plain(Constant.Axiom(Signature(Name(name), Nil, tpe)))

  private def definition(name: String, tpe: Expr, value: Expr): Decl =
    Decl.Plain(Constant.Definition(Signature(Name(name), Nil, tpe), value, Hints.Regular(1)))

  test("a sort is in the next one, if its universe parameters are declared"):
    assertEquals(run(Fixture.checkedType(Prop)), Right(tpe))
    assertEquals(run(Fixture.checkedType(Sort(u))), Right(Sort(Level.Succ(u))))
    val w = Level.Param(Name("w"))
    assertEquals(error(Sort(w)), Some(KernelError.UndeclaredLevelParam(w)))

  test("a constant has its declared type, at the universe levels given"):
    assertEquals(run(Fixture.checkedType(a)), Right(capA))
    val alpha = local("α", tpe)
    val idAtOne = Expr.pis(Vector(alpha, local("x", alpha)), alpha)
    assertEquals(run(Fixture.checkedType(Expr.const(Name("id"), Level(1)))), Right(idAtOne))

  test("a constant must exist, with as many universe levels as it has parameters"):
    assertEquals(error(const("missing")), Some(KernelError.UnknownConstant(Name("missing"))))
    assertEquals(error(const("id")), Some(KernelError.WrongLevelCount(Name("id"), 1, 0)))

  test("an application has the type of the function's result"):
    assert(hasType(App(f, a), capA))
    assert(hasType(App(idA, App(f, a)), capA))
    assert(hasType(Expr.const(Name("id"), Level(1)).applyTo(List(capA, a)), capA))

  test("an argument must have the type the function takes"):
    assert(error(App(f, zero)).exists(_.isInstanceOf[KernelError.TypeMismatch]))
    assert(error(App(a, b)).exists(_.isInstanceOf[KernelError.NotAFunction]))

  test("a function has a dependent function type"):
    val x = local("x", capA)
    assertEquals(
      run(Fixture.checkedType(Expr.lams(Vector(x), App(f, x)))),
      Right(arrow(capA, capA))
    )
    val alpha = local("α", tpe)
    val y = local("y", alpha)
    assertEquals(
      run(Fixture.checkedType(Expr.lams(Vector(alpha, y), y))),
      Right(Expr.pis(Vector(alpha, y), alpha))
    )

  test("a function type is in the universe of its domain and result, or a proposition"):
    assert(hasType(arrow(capA, capA), tpe))
    assert(hasType(arrow(tpe, capA), Sort(Level(2))))
    // A Pi type with a propositional codomain lives in Prop regardless of the domain's universe.
    assert(hasType(arrow(tpe, const("P")), Prop))
    assert(hasType(Pi(Name("p"), Prop, BVar(0)), Prop))

  test("a let is checked with its value in place"):
    assert(hasType(Let(Name("x"), capA, a, App(f, BVar(0))), capA))
    assert(
      error(Let(Name("x"), capA, zero, BVar(0))).exists(_.isInstanceOf[KernelError.TypeMismatch])
    )

  test("a term must be closed"):
    assertEquals(error(BVar(0)), Some(KernelError.LooseBoundVariable(BVar(0))))

  test("a number literal is a Nat, and is never negative"):
    assertEquals(run(Fixture.checkedType(lit(3))), Right(nat))
    assertEquals(Literal.nat(3), Some(Literal.Nat(3)))
    assertEquals(Literal.nat(0), Some(Literal.Nat(0)))
    assertEquals(Literal.nat(-1), None)

  test("an argument eagerReduce _ _ has its type compared computing numbers, even under binders"):
    // `need x _` takes an `M (2 + (fun _ => 2) x)`, which is `M 4` only by computing with `x` free.
    val (x, alpha) = (local("x", nat), local("α", tpe))
    val value = local("a", alpha)
    val m = const("M")
    val open = const("Nat", "add").applyTo(List(lit(2), App(Lam(Name("y"), nat, lit(2)), x)))
    def taking(arg: Expr) = List(
      axiom("M", arrow(nat, tpe)),
      axiom("m", App(m, lit(4))),
      // The name eagerReduce enables arithmetic while comparing the argument's type.
      definition(
        "eagerReduce",
        Expr.pis(Vector(alpha, value), alpha),
        Expr.lams(Vector(alpha, value), value)
      ),
      axiom("need", Expr.pis(Vector(x), arrow(App(m, open), nat))),
      definition("d", arrow(nat, nat), Expr.lams(Vector(x), const("need").applyTo(List(x, arg))))
    )
    val eager = const("eagerReduce").applyTo(List(App(m, lit(4)), const("m")))
    assertEquals(added(taking(eager)*), None)
    assert(added(taking(const("m"))*).exists(_.isInstanceOf[KernelError.TypeMismatch]))

  test("a projection has the type of the field"):
    assert(hasType(Proj(Name("Prod"), 0, pair), capA))
    assert(hasType(Proj(Name("Prod"), 1, pair), nat))

  test("a projection needs a structure and a field that it has"):
    def invalid(e: Expr) = error(e).exists(_.isInstanceOf[KernelError.InvalidProjection])
    assert(invalid(Proj(Name("Prod"), 2, pair)))
    assert(invalid(Proj(Name("Nat"), 0, zero)))
    assert(invalid(Proj(Name("Prod"), 0, a)))
end InferSuite
