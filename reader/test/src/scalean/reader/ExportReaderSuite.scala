package scalean.reader

import scalean.kernel.*

class ExportReaderSuite extends munit.FunSuite:
  private val header = """{"meta":{"format":{"version":"3.1.0"}}}"""

  private def read(lines: String*): List[Either[ExportError, Decl]] =
    ExportReader.read((header +: lines).iterator).toList

  // Term 0 is Prop. Name 1 is p.
  private val prop = """{"ie":0,"sort":0}"""
  private val p = """{"in":1,"str":{"pre":0,"str":"p"}}"""

  test("an axiom is read with its name and type"):
    val axiom = """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"""
    val expected: Constant.Plain = Constant.Axiom(Signature(Name("p"), Nil, Expr.Prop))
    assertEquals(read(prop, p, axiom), List(Right(Decl.Plain(expected))))

  test("a file must start with a header"):
    assertEquals(
      ExportReader.read(Iterator(prop)).toList,
      List(Left(ExportError.Malformed(1, "the file does not start with a \"meta\" record")))
    )
    assertEquals(
      ExportReader.read(Iterator.empty).toList,
      List(Left(ExportError.Malformed(1, "the file is empty")))
    )

  test("another version of the format is not supported"):
    val other = """{"meta":{"format":{"version":"2.0.0"}}}"""
    assertEquals(
      ExportReader.read(Iterator(other)).toList,
      List(Left(ExportError.Unsupported(1, "export format version 2.0.0")))
    )

  test("reading stops at the first line that cannot be read"):
    val read2 = read(prop, """{"ie":1,"app":{"fn":0,"arg":7}}""", p)
    assertEquals(read2, List(Left(ExportError.Malformed(3, "term 7 is used before it is defined"))))

  test("a line nested too deeply to read is not supported, and one that is not text is malformed"):
    val deep = "[" * 10_000_000
    assertEquals(
      read(prop, deep, p),
      List(Left(ExportError.Unsupported(3, "a record nested this deeply")))
    )
    val cause = java.nio.charset.MalformedInputException(1)
    // BufferedReader.lines wraps a decoding failure in UncheckedIOException.
    def undecodable: String = throw java.io.UncheckedIOException(cause) // scalafix:ok
    val lines = Iterator(header, prop) ++ Iterator.continually(undecodable)
    assertEquals(
      ExportReader.read(lines).toList,
      List(Left(ExportError.Malformed(3, "the line is not text in UTF-8")))
    )

  test("lines parsed ahead on other threads are read as they are otherwise"):
    val axiom = """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":false}}"""
    // The line number must survive several batches of blank lines.
    val valid = List(header, prop, p, axiom) ++ List.fill(5000)("")
    val lines = valid ++ List("{", axiom)
    val expected = ExportReader.read(lines.iterator).toList
    assertEquals(
      expected.last,
      Left(ExportError.Malformed(valid.length + 1, "unexpected end of line"))
    )
    scala.util.Using.resource(Ahead(threads = 3)): ahead =>
      assertEquals(ExportReader.read(lines.iterator, Some(ahead)).toList, expected)

  test("an index is defined once"):
    assertEquals(read(prop, prop), List(Left(ExportError.Malformed(3, "term 0 is defined twice"))))

  test("indices need not be consecutive, or in order"):
    val far = 1_000_000_000_000L
    def propAt(index: Long) = s"""{"ie":$index,"sort":0}"""
    def axiomOfType(index: Long) =
      s"""{"axiom":{"name":1,"levelParams":[],"type":$index,"isUnsafe":false}}"""
    val expected: Constant.Plain = Constant.Axiom(Signature(Name("p"), Nil, Expr.Prop))
    for index <- List(far, 5L) do
      assertEquals(
        read(p, propAt(index), propAt(1), axiomOfType(index)),
        List(Right(Decl.Plain(expected)))
      )
      assertEquals(
        read(propAt(index), propAt(index)),
        List(Left(ExportError.Malformed(3, s"term $index is defined twice")))
      )
    assertEquals(
      read(propAt(far), propAt(far - 1), """{"ie":0,"app":{"fn":1,"arg":1}}"""),
      List(Left(ExportError.Malformed(4, "term 1 is used before it is defined")))
    )

  test("every number in the format is a natural number"):
    assertEquals(
      read("""{"ie":-1,"sort":0}"""),
      List(Left(ExportError.Malformed(2, "a negative number: -1")))
    )
    assertEquals(
      read("""{"in":1,"num":{"pre":0,"i":-3}}"""),
      List(Left(ExportError.Malformed(2, "a negative number: -3")))
    )

  test("a record is of exactly one kind"):
    val both = """{"ie":1,"sort":0,"bvar":0}"""
    assertEquals(
      read(both),
      List(Left(ExportError.Malformed(2, "expected a record of exactly one kind")))
    )

  test("declarations marked unsafe or partial are left out, unread"):
    val unsafeAxiom = """{"axiom":{"name":1,"levelParams":[],"type":0,"isUnsafe":true}}"""
    // Term 9 is undefined. Looking up the body of a skipped definition would fail.
    def definition(safety: String) =
      s"""{"def":{"name":1,"levelParams":[],"type":0,"value":9,"hints":"opaque","safety":"$safety","all":[1]}}"""
    assertEquals(read(prop, p, unsafeAxiom), Nil)
    assertEquals(read(prop, p, definition("unsafe")), Nil)
    assertEquals(read(prop, p, definition("partial")), Nil)
    assertEquals(
      read(prop, p, definition("safe")),
      List(Left(ExportError.Malformed(4, "term 9 is used before it is defined")))
    )

  test("a theorem is read whatever it is marked: Lean has no unsafe theorems"):
    val theorem =
      """{"thm":{"name":1,"levelParams":[],"type":0,"value":9,"all":[1],"isUnsafe":true}}"""
    // The bogus safety flag must not hide a missing proof.
    assertEquals(
      read(prop, p, theorem),
      List(Left(ExportError.Malformed(4, "term 9 is used before it is defined")))
    )

  test("a number beyond 64 bits is not supported"):
    assertEquals(
      read("""{"in":1,"num":{"pre":0,"i":99999999999999999999}}"""),
      List(Left(ExportError.Unsupported(2, "a number beyond 64 bits")))
    )

  test("a file with metadata is declined, wherever the metadata is"):
    assertEquals(
      read(prop, """{"ie":1,"mdata":{"data":{},"expr":0}}"""),
      List(Left(ExportError.Unsupported(3, "metadata")))
    )

  test("an inductive declaration is left out only if all its types are marked, as Lean does"):
    def record(types: Boolean, ctors: Boolean) =
      s"""{"inductive":{"types":[{"isUnsafe":$types}],"ctors":[{"isUnsafe":$ctors}],"recs":[]}}"""
    assertEquals(read(record(types = true, ctors = true)), Nil)
    assertEquals(
      read(record(types = true, ctors = false)),
      List(
        Left(
          ExportError.Malformed(2, "a constructor or recursor not marked unsafe, of types that are")
        )
      )
    )
    // A safe type makes the reader check the block and notice the missing fields.
    assert(read(record(types = false, ctors = true)).exists(_.isLeft))

  test("a record of an unknown kind is not supported, whatever it is marked"):
    for marked <- List("true", "false") do
      assertEquals(
        read(s"""{"structure":{"name":1,"isUnsafe":$marked}}"""),
        List(Left(ExportError.Unsupported(2, "a record of kind \"structure\"")))
      )
end ExportReaderSuite
