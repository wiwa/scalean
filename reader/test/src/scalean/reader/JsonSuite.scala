package scalean.reader

import Json.*

class JsonSuite extends munit.FunSuite:
  test("values of every kind parse"):
    assertEquals(Json.parse("null"), Right(Null))
    assertEquals(Json.parse("true"), Right(Bool(true)))
    assertEquals(Json.parse("-12"), Right(Num(-12)))
    assertEquals(Json.parse(""""ab""""), Right(Str("ab")))
    assertEquals(Json.parse("[]"), Right(Arr(Nil)))
    assertEquals(Json.parse("{}"), Right(Obj(Map.empty)))

  test("objects and arrays nest, and spaces between tokens are skipped"):
    val text = """ { "in" : 3 , "app" : { "fn" : 1 , "arg" : [ 2 , false ] } } """
    val expected = Obj(
      Map(
        "in" -> Num(3),
        "app" -> Obj(Map("fn" -> Num(1), "arg" -> Arr(List(Num(2), Bool(false)))))
      )
    )
    assertEquals(Json.parse(text), Right(expected))

  test("escapes in strings are decoded"):
    assertEquals(Json.parse(""""a\"b\\c\/d\n\té""""), Right(Str("a\"b\\c/d\n\té")))

  test("a four-digit escape names a character by its code"):
    assertEquals(Json.parse("\"\\u0041\\u00e9\""), Right(Str("A" + 0xe9.toChar)))

  test("a surrogate pair is one character, and half of one is U+FFFD, as Lean reads it"):
    assertEquals(Json.parse("\"\\ud83d\\ude00\"").map(_ == Str("😀")), Right(true))
    assertEquals(Json.parse("\"\\ud83d\""), Right(Str("\ufffd")))
    assertEquals(Json.parse("\"\\ude00x\""), Right(Str("\ufffdx")))
    // An unpaired high surrogate must leave the next escape intact.
    assertEquals(Json.parse("\"\\ud83d\\u0041\""), Right(Str("\ufffdA")))

  test("the digits of an escape are ASCII hex digits"):
    // Java accepts Arabic-Indic digits in hex input.
    assert(Json.parse("\"\\u٠٠٤١\"").isLeft)

  test("text that is not one JSON value is refused"):
    val broken = List(
      "",
      "{",
      "[1,]",
      """{"a" 1}""",
      """"open""",
      "nul",
      "1 2",
      """"\x"""",
      """"\u12"""",
      "1.5",
      "99999999999999999999",
      // Lean rejects leading zeros and unescaped control characters.
      "01",
      "[-01]",
      "\"a\tb\"",
      "\"\\na\u0001\""
    )
    for text <- broken do assert(Json.parse(text).isLeft, s"accepted: $text")
end JsonSuite
