package scalean.kernel

import Level.*

class LevelSuite extends munit.FunSuite:
  private val (u, v) = (Param(Name("u")), Param(Name("v")))
  private val one = Succ(Zero)

  test("a level is at most itself, its successor, and a maximum it is part of"):
    assert(u <= u)
    assert(u <= Succ(u))
    assert(u <= Max(u, v))
    assert(Zero <= u)

  test("a level is not at most a smaller or an unrelated one"):
    assert(!(Succ(u) <= u))
    assert(!(Max(u, v) <= u))
    assert(!(u <= v))
    assert(!(one <= u))

  test("imax is zero exactly when its right side is"):
    assert(IMax(u, Zero).isZero)
    assert(IMax(one, Zero).isZero)
    assert(!IMax(Zero, u).isZero)
    assert(!IMax(one, u).isZero)
    assert(!IMax(one, u).isNonZero)
    assert(IMax(u, one).isNonZero)

  test("imax is max when its right side is positive"):
    assert(IMax(u, Succ(v)) === Max(u, Succ(v)))
    assert(IMax(u, v) <= Max(u, v))
    // With `v = 0` and `u = 1`, the left side is 1 and the right side 0.
    assert(!(Max(u, v) <= IMax(u, v)))

  test("an imax whose sides depend on the same parameter is split on that parameter"):
    assert(IMax(u, u) === u)
    assert(IMax(IMax(u, v), v) === IMax(u, v))
    assert(Max(IMax(u, v), v) === IMax(u, v))
    assert(!(IMax(u, v) === IMax(v, u)))

  test("a parameter is neither zero nor positive"):
    assert(!u.isZero)
    assert(!u.isNonZero)
    assert(Succ(u).isNonZero)
    assert(Max(u, one).isNonZero)

  test("equal levels need not be written alike"):
    assert(Max(u, v) === Max(v, u))
    assert(Max(u, u) === u)
    assert(Succ(Max(u, v)) === Max(Succ(u), Succ(v)))
    assert(Level(2) === Succ(Succ(Zero)))

  test("instantiate replaces the parameters it is given and keeps the others"):
    val subst = Map(Name("u") -> one)
    assertEquals(Max(u, Succ(v)).instantiate(subst), Max(one, Succ(v)))

  test("instantiate simplifies a max or imax whose parts change, as Lean's kernel does"):
    val zeros = Map(Name("u") -> Zero, Name("v") -> Zero)
    val uIsV = Map(Name("u") -> v)
    assertEquals(Max(u, v).instantiate(zeros), Zero)
    assertEquals(IMax(u, one).instantiate(zeros), one)
    assertEquals(IMax(one, u).instantiate(uIsV), v)
    assertEquals(Max(Succ(u), u).instantiate(uIsV), Succ(v))
    assertEquals(Max(Zero, u).instantiate(Map(Name("v") -> one)), Max(Zero, u))
end LevelSuite
