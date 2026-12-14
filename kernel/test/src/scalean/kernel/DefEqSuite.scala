package scalean.kernel

import Expr.{const as _, *}
import Fixture.*

class DefEqSuite extends munit.FunSuite:
  /** Whether `t` and `s` are found equal, asked in both orders. */
  private def equal(t: Expr, s: Expr): Boolean =
    val (one, other) = (run(Fixture.equal(t, s)), run(Fixture.equal(s, t)))
    assertEquals(one, other, s"the answer for $t and $s depends on their order")
    one == Right(true)

  private val x = local("x", capA)

  test("terms equal up to reduction are equal"):
    assert(equal(App(idA, a), a))
    assert(equal(App(f, App(idA, a)), App(f, a)))
    assert(equal(Let(Name("x"), capA, a, App(f, BVar(0))), App(f, a)))
    assert(equal(Proj(Name("Prod"), 0, pair), a))

  test("different constants are different, and an opaque constant is not its value"):
    assert(!equal(a, b))
    assert(!equal(App(f, a), App(f, b)))
    assert(!equal(App(idA, a), b))
    assert(!equal(secret, a))

  test("functions are equal when their bodies are, whatever their binders are called"):
    val y = local("y", capA)
    assert(equal(Expr.lams(Vector(x), App(idA, x)), Expr.lams(Vector(y), y)))
    assert(equal(Expr.pis(Vector(x), capA), Expr.pis(Vector(y), capA)))
    assert(!equal(Expr.lams(Vector(x), a), Expr.lams(Vector(x), b)))
    assert(!equal(arrow(capA, capA), arrow(nat, capA)))

  test("a function is equal to its eta expansion"):
    assert(equal(Expr.lams(Vector(x), App(f, x)), f))
    assert(equal(Expr.lams(Vector(x), App(idA, x)), idA))
    assert(!equal(Expr.lams(Vector(x), App(f, App(f, x))), f))

  test("two proofs of one proposition are equal, two elements of a type are not"):
    assert(equal(h1, h2))
    assert(!equal(a, b))
    assert(!equal(h1, a))

  test("two elements of a type with one constructor and no fields are equal"):
    assert(equal(local("x", one), local("y", one)))
    assert(equal(local("x", one), const("One", "mk")))
    assert(!equal(local("x", nat), local("y", nat)))

  test("a structure is equal to its constructor applied to its projections"):
    val p = local("p", prod.applyTo(List(capA, nat)))
    val fields = List(Proj(Name("Prod"), 0, p), Proj(Name("Prod"), 1, p))
    assert(equal(prodMk.applyTo(List(capA, nat) ++ fields), p))
    assert(!equal(prodMk.applyTo(List(capA, nat) ++ fields.take(1) :+ zero), p))

  test("a number literal is equal to the constructors it stands for"):
    assert(equal(lit(0), zero))
    assert(equal(lit(3), App(succ, lit(2))))
    assert(equal(lit(2), App(succ, App(succ, zero))))
    assert(equal(two, lit(2)))
    assert(equal(const("Nat", "add").applyTo(List(lit(2), lit(2))), lit(4)))
    assert(!equal(lit(2), lit(3)))
    assert(!equal(App(succ, local("n", nat)), zero))

  test("the successors of equal numbers are equal"):
    val n = local("n", nat)
    assert(equal(App(succ, n), App(succ, n)))
    assert(!equal(App(succ, n), App(succ, local("m", nat))))
    assert(!equal(App(succ, n), n))

  test("sorts are equal when their levels mean the same"):
    assert(equal(Sort(Level.Max(u, v)), Sort(Level.Max(v, u))))
    assert(equal(Sort(Level.Succ(Level.Max(u, v))), Sort(Level.Max(Level.Succ(u), Level.Succ(v)))))
    assert(equal(Sort(Level.IMax(u, Level.Zero)), Prop))
    assert(!equal(Sort(u), Sort(v)))
    assert(!equal(Sort(Level.IMax(u, v)), Sort(Level.Max(u, v))))

  test("a constant at different universe levels is not one constant"):
    val id = Name("id")
    assert(equal(Expr.const(id, Level.Max(u, v)), Expr.const(id, Level.Max(v, u))))
    assert(!equal(Expr.const(id, u).applyTo(List(Sort(Level(1)))), Expr.const(id, v)))
end DefEqSuite
