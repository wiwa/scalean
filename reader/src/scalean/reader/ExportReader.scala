package scalean.reader

import java.io.UncheckedIOException
import java.nio.charset.CharacterCodingException

import scala.annotation.tailrec
import scala.collection.mutable.{ArrayBuffer, LongMap}

import scalean.kernel.*

enum ExportError derives CanEqual:
  case Malformed(line: Int, reason: String)

  /** The line may be valid, but uses something this reader does not handle. */
  case Unsupported(line: Int, what: String)

/** Reads Lean's export format 3.1. After the header, each JSON record defines an indexed name,
  * universe level or term, or declares constants using earlier indices.
  */
object ExportReader:
  /** Read declarations in file order. Omit unsafe and partial declarations, as Lean 4.36 does in
    * `Lean/Replay.lean`. References to them are then checked as missing constants.
    *
    * Parsing ahead preserves the order of records and errors, including UTF-8 failures raised by
    * the input iterator.
    */
  def read(
      lines: Iterator[String],
      ahead: Option[Ahead] = None
  ): Iterator[Either[ExportError, Decl]] =
    val file = new ExportReader
    // Lines can be parsed independently. Resolving indices requires file order.
    val parsed = ahead match
      case Some(threads) => threads.map(lines)(parse)
      case None          => lines.map(parse)
    var lineNumber = 0
    var ended = false

    def nextRecord(): Either[ExportError, Option[Decl]] =
      lineNumber += 1
      try
        if parsed.hasNext then file.record(parsed.next(), lineNumber)
        else
          ended = true
          file.end(lineNumber)
      catch
        case e: UncheckedIOException if e.getCause.isInstanceOf[CharacterCodingException] =>
          Left(ExportError.Malformed(lineNumber, "the line is not text in UTF-8"))

    @tailrec def next(): Option[Either[ExportError, Decl]] =
      if ended then None
      else
        nextRecord() match
          case Right(Some(declaration)) => Some(Right(declaration))
          case Right(None)              => next()
          case Left(error)              =>
            ended = true
            Some(Left(error))

    Iterator.continually(next()).takeWhile(_.isDefined).flatten
  end read

  /** The consumer supplies the line number after parallel parsing. `None` denotes a blank line. */
  private type Parsed = Either[Int => ExportError, Option[Json]]

  private def parse(line: String): Parsed =
    try
      if line.isBlank then Right(None)
      else
        Json.parse(line) match
          case Left(Json.Failure.Malformed(reason)) => Left(ExportError.Malformed(_, reason))
          case Left(Json.Failure.Unsupported(what)) => Left(ExportError.Unsupported(_, what))
          case Right(json)                          => Right(Some(json))
    // Lean exports subterms by index, so deep terms usually have shallow JSON records.
    // Lean 4.36 and scalean both read a test record nested a million levels deep.
    // TODO(disagreement): revisit recursive parsing if a Lean export exhausts the stack.
    catch
      case _: StackOverflowError =>
        Left(ExportError.Unsupported(_, "a record nested this deeply"))

  private val supportedFormat = "3.1."

  /** Lean stores definition heights as unsigned 32-bit integers. */
  private val maxHeight = 0xffffffffL

  private final class Line(val number: Int)

  private type Read[+A] = Either[ExportError, A]

  private def malformed(reason: String)(using line: Line): Left[ExportError, Nothing] =
    Left(ExportError.Malformed(line.number, reason))

  private def unsupported(what: String)(using line: Line): Left[ExportError, Nothing] =
    Left(ExportError.Unsupported(line.number, what))

  private def readAll[A, B](items: List[A])(decode: A => Read[B]): Read[List[B]] =
    val decoded = List.newBuilder[B]
    @tailrec def go(remaining: List[A]): Read[List[B]] = remaining match
      case Nil          => Right(decoded.result())
      case item :: rest =>
        decode(item) match
          case Right(value) =>
            decoded += value
            go(rest)
          case Left(error) => Left(error)
    go(items)

  /** Names and levels reserve index 0. Lean normally writes contiguous indices, so the dense prefix
    * uses an array. This cut the tables for `Init` from 208 MB to 37 MB. The format allows sparse
    * indices, which go in the map.
    */
  private final class Table[A](kind: String, zero: Option[A]):
    private val inOrder = ArrayBuffer.from(zero)
    private val others = LongMap.empty[A]

    def define(index: Long, value: A)(using Line): Read[Unit] =
      if find(index).isDefined then malformed(s"$kind $index is defined twice")
      else
        if index == inOrder.length then inOrder += value else others(index) = value
        Right(())

    def apply(index: Long)(using Line): Read[A] = find(index) match
      case Some(value) => Right(value)
      case None        => malformed(s"$kind $index is used before it is defined")

    private def find(index: Long): Option[A] =
      if 0 <= index && index < inOrder.length then Some(inOrder(index.toInt))
      else others.get(index)
  end Table

  /** An indexed record has one tag in addition to its index, for example `app` beside `ie`. */
  private type Kind = (tag: String, body: Json)

  extension (json: Json)
    private def has(key: String): Boolean = json match
      case Json.Obj(fields) => fields.contains(key)
      case _                => false

  extension (json: Json)(using Line)
    private def field(key: String): Read[Json] = json match
      case Json.Obj(fields) =>
        fields.get(key) match
          case Some(value) => Right(value)
          case None        => malformed(s"missing field \"$key\"")
      case _ => malformed(s"expected an object with field \"$key\"")

    private def read[A](key: String)(decode: Json => Read[A]): Read[A] =
      json.field(key).flatMap(decode)

    private def kind(index: String = ""): Read[Kind] = json match
      case Json.Obj(fields) =>
        fields.iterator.filter((key, _) => key != index).toList match
          case List((tag, body)) => Right((tag, body))
          case _                 => malformed("expected a record of exactly one kind")
      case _ => malformed("expected an object")

    /** Lean exports numeric fields from `Nat`. */
    private def natural: Read[Long] = json match
      case Json.Num(n) if n >= 0 => Right(n)
      case Json.Num(n)           => malformed(s"a negative number: $n")
      case _                     => malformed("expected a number")
    private def int: Read[Int] =
      json.natural.flatMap: n =>
        if n.isValidInt then Right(n.toInt) else malformed(s"number out of range: $n")
    private def string: Read[String] = json match
      case Json.Str(s) => Right(s)
      case _           => malformed("expected a string")
    private def bool: Read[Boolean] = json match
      case Json.Bool(b) => Right(b)
      case _            => malformed("expected true or false")
    private def list: Read[List[Json]] = json match
      case Json.Arr(items) => Right(items)
      case _               => malformed("expected an array")

    private def readList[A](key: String)(decode: Json => Read[A]): Read[List[A]] =
      json.read(key)(_.list).flatMap(readAll(_)(decode))
  end extension
end ExportReader

/** Index tables and header state for a single export. */
private final class ExportReader:
  import ExportReader.*

  private val names = Table[Name]("name", Some(Name.Anonymous))
  private val levels = Table[Level]("level", Some(Level.Zero))
  private val exprs = Table[Expr]("term", None)
  private var sawHeader = false

  /** `None` covers the header, blank lines, index definitions and skipped declarations. */
  def record(line: Parsed, number: Int): Either[ExportError, Option[Decl]] = line match
    case Left(error)       => Left(error(number))
    case Right(None)       => Right(None)
    case Right(Some(json)) =>
      entry(json)(using Line(number))

  def end(number: Int): Either[ExportError, Option[Decl]] =
    if sawHeader then Right(None) else Left(ExportError.Malformed(number, "the file is empty"))

  private def entry(json: Json)(using Line): Read[Option[Decl]] =
    if !sawHeader then header(json).map(_ => None)
    else if json.has("in") then define(json, "in", names)(name)
    else if json.has("il") then define(json, "il", levels)(level)
    else if json.has("ie") then define(json, "ie", exprs)(expr)
    else json.kind().flatMap(declaration)

  private def define[A](json: Json, key: String, table: Table[A])(decode: Kind => Read[A])(using
      Line
  ): Read[Option[Decl]] =
    for
      index <- json.read(key)(_.natural)
      kind <- json.kind(key)
      value <- decode(kind)
      _ <- table.define(index, value)
    yield None

  private def nameAt(index: Json)(using Line): Read[Name] = index.natural.flatMap(names(_))
  private def levelAt(index: Json)(using Line): Read[Level] = index.natural.flatMap(levels(_))
  private def exprAt(index: Json)(using Line): Read[Expr] = index.natural.flatMap(exprs(_))

  private def header(json: Json)(using Line): Read[Unit] =
    if !json.has("meta") then malformed("the file does not start with a \"meta\" record")
    else
      json
        .read("meta")(_.read("format")(_.read("version")(_.string)))
        .flatMap: version =>
          // Lean 4.36 skips the header in LeanExport/Parse.lean. con-leche also ignores the
          // version. Decline unfamiliar formats because record meanings can change.
          // TODO(disagreement): check the schema when Lean exports a new format.
          if !version.startsWith(supportedFormat) then
            unsupported(s"export format version $version")
          else
            sawHeader = true
            Right(())

  private def name(kind: Kind)(using Line): Read[Name] = kind match
    case ("str", part) =>
      for
        prefix <- part.read("pre")(nameAt)
        suffix <- part.read("str")(_.string)
      yield Name.Str(prefix, suffix)
    case ("num", part) =>
      for
        prefix <- part.read("pre")(nameAt)
        suffix <- part.read("i")(_.natural)
      yield Name.Num(prefix, suffix)
    case (other, _) => malformed(s"unknown kind of name: $other")

  private def level(kind: Kind)(using Line): Read[Level] =
    def pair(of: Json, mk: (Level, Level) => Level): Read[Level] =
      of.list.flatMap:
        case List(a, b) => levelAt(a).flatMap(left => levelAt(b).map(mk(left, _)))
        case _          => malformed(s"\"${kind.tag}\" needs two levels")
    kind match
      case ("succ", of)  => levelAt(of).map(Level.Succ(_))
      case ("max", of)   => pair(of, Level.Max(_, _))
      case ("imax", of)  => pair(of, Level.IMax(_, _))
      case ("param", of) => nameAt(of).map(Level.Param(_))
      case (other, _)    => malformed(s"unknown kind of level: $other")

  private def expr(kind: Kind)(using Line): Read[Expr] =
    // Binder names appear in diagnostics. Implicitness matters only during elaboration.
    def binder(b: Json, mk: (Name, Expr, Expr) => Expr): Read[Expr] =
      for
        name <- b.read("name")(nameAt)
        tpe <- b.read("type")(exprAt)
        body <- b.read("body")(exprAt)
      yield mk(name, tpe, body)
    kind match
      case ("bvar", index) =>
        index.int.flatMap: n =>
          if n > Expr.MaxBVarIndex then malformed(s"bound variable index out of range: $n")
          else Right(Expr.BVar(n))
      case ("sort", of) => levelAt(of).map(Expr.Sort(_))
      case ("const", c) =>
        for
          name <- c.read("name")(nameAt)
          levels <- c.readList("us")(levelAt)
        yield Expr.Const(name, levels)
      case ("app", app) =>
        for
          fn <- app.read("fn")(exprAt)
          arg <- app.read("arg")(exprAt)
        yield Expr.App(fn, arg)
      case ("lam", b)     => binder(b, Expr.Lam(_, _, _))
      case ("forallE", b) => binder(b, Expr.Pi(_, _, _))
      // Typing ignores the nondep hint. Lean compares it in generated recursors and rejects
      // tests/good/let-marks-differ.ndjson. scalean, con-leche and nanoda accept that file.
      // TODO(disagreement): revisit if the hint affects typing.
      case ("letE", let) =>
        for
          name <- let.read("name")(nameAt)
          tpe <- let.read("type")(exprAt)
          value <- let.read("value")(exprAt)
          body <- let.read("body")(exprAt)
        yield Expr.Let(name, tpe, value, body)
      case ("proj", proj) =>
        for
          name <- proj.read("typeName")(nameAt)
          index <- proj.read("idx")(_.int)
          struct <- proj.read("struct")(exprAt)
        yield Expr.Proj(name, index, struct)
      case ("natVal", number) =>
        number.string.flatMap: digits =>
          val written = digits.nonEmpty && digits.forall(c => c >= '0' && c <= '9')
          val literal = Option.when(written)(BigInt(digits)).flatMap(Literal.nat)
          literal match
            case Some(value) => Right(Expr.Lit(value))
            case None        => malformed(s"not a natural number: $digits")
      case ("strVal", text) => text.string.map(value => Expr.Lit(Literal.Str(value)))
      // Lean looks through metadata during type inference and compares it in generated
      // constants, so erasing it can change the verdict. con-leche stops with an error.
      // TODO(disagreement): match Lean's handling if exports with `--export-mdata` matter.
      case ("mdata", _) => unsupported("metadata")
      case (other, _)   => malformed(s"unknown kind of term: $other")
    end match
  end expr

  private def declaration(kind: Kind)(using Line): Read[Option[Decl]] =
    val body = kind.body
    def value = body.read("value")(exprAt)
    // Check the flags before reading the body. Skipped declarations can omit its fields.
    def readDeclaration: Read[Decl] = kind.tag match
      case "axiom" => signature(body).map(sig => Decl.Plain(Constant.Axiom(sig)))
      case "thm"   =>
        for
          sig <- signature(body)
          proof <- value
        yield Decl.Plain(Constant.Theorem(sig, proof))
      case "opaque" =>
        for
          sig <- signature(body)
          definition <- value
        yield Decl.Plain(Constant.Opaque(sig, definition))
      case "quot" =>
        for
          sig <- signature(body)
          kind <- body.read("kind")(quotKind)
        yield Decl.Quot(Constant.Quot(sig, kind))
      case "inductive" => inductive(body)
      case "def"       =>
        for
          sig <- signature(body)
          definition <- value
          info <- body.read("hints")(hints)
        yield Decl.Plain(Constant.Definition(sig, definition, info))
      case other => unsupported(s"a record of kind \"$other\"")
    isUnsafe(kind).flatMap:
      case true  => Right(None)
      case false => readDeclaration.map(Some(_))
  end declaration

  /** Theorems and quotient constants have no safety flag in Lean's format. Ignore any such field on
    * those records.
    */
  private def isUnsafe(kind: Kind)(using Line): Read[Boolean] =
    def flagged(json: Json): Read[Boolean] =
      if json.has("isUnsafe") then json.read("isUnsafe")(_.bool) else Right(false)
    kind.tag match
      case "axiom" | "opaque" => flagged(kind.body)
      case "thm" | "quot"     => Right(false)
      case "def"              =>
        kind.body
          .read("safety")(_.string)
          .flatMap:
            case "safe"               => Right(false)
            case "unsafe" | "partial" => Right(true)
            case other                => malformed(s"unknown safety: $other")
      case "inductive" =>
        // Lean's exporter marks the whole block uniformly. Hand-written exports may mix flags,
        // so read the flags of each part before deciding whether to skip the block.
        for
          types <- kind.body.readList("types")(flagged)
          ctors <- kind.body.readList("ctors")(flagged)
          recs <- kind.body.readList("recs")(flagged)
          unsafe <-
            if types.isEmpty then malformed("an inductive declaration without types")
            else if !types.forall(identity) then Right(false)
            else if ctors.forall(identity) && recs.forall(identity) then Right(true)
            else malformed("a constructor or recursor not marked unsafe, of types that are")
        yield unsafe
      // Lean rejects unknown declaration tags and con-leche stops with an error.
      // The reader cannot determine which constants such a record would introduce.
      // TODO(disagreement): support new kinds when Lean's exporter writes them.
      case other => unsupported(s"a record of kind \"$other\"")
    end match
  end isUnsafe

  private def signature(json: Json)(using Line): Read[Signature] =
    for
      name <- json.read("name")(nameAt)
      params <- json.readList("levelParams")(nameAt)
      tpe <- json.read("type")(exprAt)
    yield Signature(name, params, tpe)

  private def hints(json: Json)(using Line): Read[Hints] = json match
    case Json.Str("opaque")       => Right(Hints.Opaque)
    case Json.Str("abbrev")       => Right(Hints.Abbrev)
    case _ if json.has("regular") =>
      json
        .read("regular")(_.natural)
        .flatMap: height =>
          if height > maxHeight then malformed(s"height out of range: $height")
          else Right(Hints.Regular(height))
    case _ => malformed("unknown reducibility hints")

  private def quotKind(json: Json)(using Line): Read[QuotKind] =
    json.string.flatMap:
      case "type" => Right(QuotKind.Type)
      case "ctor" => Right(QuotKind.Ctor)
      case "lift" => Right(QuotKind.Lift)
      case "ind"  => Right(QuotKind.Ind)
      case other  => malformed(s"unknown kind of quotient constant: $other")

  private def inductiveType(t: Json)(using Line): Read[Constant.Inductive] =
    for
      sig <- signature(t)
      numParams <- t.read("numParams")(_.int)
      numIndices <- t.read("numIndices")(_.int)
      all <- t.readList("all")(nameAt)
      ctors <- t.readList("ctors")(nameAt)
      numNested <- t.read("numNested")(_.int)
      isRec <- t.read("isRec")(_.bool)
      isReflexive <- t.read("isReflexive")(_.bool)
    yield Constant.Inductive(sig, numParams, numIndices, all, ctors, numNested, isRec, isReflexive)

  private def constructor(c: Json)(using Line): Read[Constant.Constructor] =
    for
      sig <- signature(c)
      induct <- c.read("induct")(nameAt)
      index <- c.read("cidx")(_.int)
      numParams <- c.read("numParams")(_.int)
      numFields <- c.read("numFields")(_.int)
    yield Constant.Constructor(sig, induct, index, numParams, numFields)

  private def recursor(r: Json)(using Line): Read[Constant.Recursor] =
    def rule(json: Json): Read[RecursorRule] =
      for
        ctor <- json.read("ctor")(nameAt)
        numFields <- json.read("nfields")(_.int)
        rhs <- json.read("rhs")(exprAt)
      yield RecursorRule(ctor, numFields, rhs)

    for
      rules <- r.readList("rules")(rule)
      sig <- signature(r)
      all <- r.readList("all")(nameAt)
      numParams <- r.read("numParams")(_.int)
      numIndices <- r.read("numIndices")(_.int)
      numMotives <- r.read("numMotives")(_.int)
      numMinors <- r.read("numMinors")(_.int)
      k <- r.read("k")(_.bool)
    yield Constant.Recursor(sig, all, numParams, numIndices, numMotives, numMinors, rules, k)
  end recursor

  private def inductive(json: Json)(using Line): Read[Decl] =
    def families(types: List[Constant.Inductive], ctors: List[Constant.Constructor]) =
      val ctorTypes = ctors.map(c => c.name -> c.sig.tpe).toMap
      readAll(types): t =>
        readAll(t.ctors): name =>
          ctorTypes.get(name) match
            case Some(tpe) => Right(name -> tpe)
            case None      => malformed(s"constructor $name of ${t.name} is missing")
        .map(InductiveType(t.name, t.sig.tpe, _))

    for
      types <- json.readList("types")(inductiveType)
      ctors <- json.readList("ctors")(constructor)
      recs <- json.readList("recs")(recursor)
      first <- types match
        case head :: _ => Right(head)
        case Nil       => malformed("an inductive declaration without types")
      declared <- families(types, ctors)
    yield Decl.Inductive(
      InductiveDecl(first.sig.levelParams, first.numParams, declared),
      types ++ ctors ++ recs
    )
  end inductive
end ExportReader
