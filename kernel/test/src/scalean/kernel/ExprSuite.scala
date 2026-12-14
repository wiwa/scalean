package scalean.kernel

import Expr.*

class ExprSuite extends munit.FunSuite:
  private val (a, b) = (Expr.const(Name("a")), Expr.const(Name("b")))
  private val x: FVar = FVar(1, Name("x"), Prop)
  private val y: FVar = FVar(2, Name("y"), x)

  test("equality ignores the names of binders, and so does the hash"):
    val (f, g) = (Lam(Name("p"), Prop, BVar(0)), Lam(Name("q"), Prop, BVar(0)))
    assertEquals(f, g)
    assertEquals(f.hashCode, g.hashCode)
    assertNotEquals(f, Lam(Name("p"), Prop, a))
    assertNotEquals(f: Expr, Pi(Name("p"), Prop, BVar(0)))

  test("free variables are equal when their ids are"):
    assertEquals(x: Expr, FVar(1, Name("renamed"), a))
    assertNotEquals(x: Expr, y: Expr)

  test("a term knows whether it has loose bound variables"):
    assert(a.isClosed)
    assert(!BVar(0).isClosed)
    assert(Lam(Name("p"), Prop, BVar(0)).isClosed)
    assert(!Lam(Name("p"), Prop, BVar(1)).isClosed)
    assert(!Let(Name("p"), Prop, a, BVar(1)).isClosed)

  test("instantiate gives the last argument to the nearest binder"):
    assertEquals(App(BVar(0), BVar(1)).instantiate(Vector(a, b)), App(b, a))

  test("instantiate counts the binders it goes under"):
    val body = Lam(Name("p"), Prop, App(BVar(0), BVar(1)))
    assertEquals(body.instantiate(a), Lam(Name("p"), Prop, App(BVar(0), a)))

  test("instantiate lowers the loose variables it does not replace"):
    assertEquals(BVar(2).instantiate(Vector(a)), BVar(1))
    assertEquals(BVar(2).instantiate(Vector(a, b)), BVar(0))

  test("instantiate returns a closed term itself, not a copy"):
    val closed = App(a, Lam(Name("p"), Prop, BVar(0)))
    assert(closed.instantiate(b) eq closed)

  test("abstractOver turns free variables into bound ones, and instantiate undoes it"):
    val body = App(App(a, x), y)
    val abstracted = body.abstractOver(Vector(x, y))
    assertEquals(abstracted, App(App(a, BVar(1)), BVar(0)))
    assertEquals(abstracted.instantiate(Vector(x, y)), body)

  test("pis binds variables outermost first, and abstracts each type over the earlier ones"):
    assertEquals(
      Expr.pis(Vector(x, y), App(y, x)),
      Pi(Name("x"), Prop, Pi(Name("y"), BVar(0), App(BVar(0), BVar(1))))
    )
    assertEquals(Expr.lams(Vector(x), x), Lam(Name("x"), Prop, BVar(0)))

  test("instantiateLevels replaces universe parameters in sorts and constants"):
    val u = Level.Param(Name("u"))
    val one = Level.Succ(Level.Zero)
    val term = App(Const(Name("f"), List(u)), Sort(Level.Succ(u)))
    val expected = App(Const(Name("f"), List(one)), Sort(Level.Succ(one)))
    assertEquals(term.instantiateLevels(Map(Name("u") -> one)), expected)
    assert(a.instantiateLevels(Map(Name("u") -> one)) eq a)

  test("Apps takes an application apart into its head and arguments"):
    val Apps(head, args) = a.applyTo(List(b, x, y))
    assertEquals(head, a)
    assertEquals(args, List[Expr](b, x, y))
    val Apps(alone, none) = a
    assertEquals(alone, a)
    assertEquals(none, Nil)

  test("a fallible replacement leaves later subterms unvisited after an error"):
    val error = KernelError.UnknownConstant(Name("a"))
    val result = App(a, b).replaceChecked: term =>
      if term == a then Left(error)
      else
        assertNotEquals(term, b)
        Right(None)
    assertEquals(result, Left(error))
end ExprSuite
