package scalean.kernel

class NameSuite extends munit.FunSuite:
  test("names are equal, and hash alike, when their components are"):
    val (n, m) = (Name("Nat", "succ"), Name.Str(Name.Str(Name.Anonymous, "Nat"), "succ"))
    assertEquals(n, m)
    assertEquals(n.hashCode, m.hashCode)
    assertNotEquals(n, Name("Nat", "zero"))
    assertNotEquals(Name.Str(Name.Anonymous, "1"): Name, Name.Num(Name.Anonymous, 1))

  test("names are joined, extended and re-rooted by component"):
    assertEquals(Name("_nested") ++ Name("List"), Name("_nested", "List"))
    assertEquals(Name("a") ++ Name.Anonymous, Name("a"))
    assertEquals(Name("_nested", "List").appendAfter("_1"), Name("_nested", "List_1"))
    assertEquals(Name.Num(Name("a"), 0).appendAfter("_1"), Name.Num(Name("a"), 0).str("_1"))
    assertEquals(
      Name("List", "cons").replacePrefix(Name("List"), Name("_nested", "List_1")),
      Name("_nested", "List_1", "cons")
    )
    assertEquals(Name("cons").replacePrefix(Name("List"), Name("x")), Name("cons"))

  test("a name prints with dots between its components"):
    assertEquals(Name("Nat", "succ").toString, "Nat.succ")
    assertEquals(Name.Num(Name("_private"), 0).str("foo").toString, "_private.0.foo")
end NameSuite
