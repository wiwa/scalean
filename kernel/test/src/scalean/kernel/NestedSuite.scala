package scalean.kernel

import scala.annotation.tailrec

import Expr.*
import Fixture.{arrow, local, tpe}

class NestedSuite extends munit.FunSuite:
  private val box = Expr.const(Name("Box"))
  private val tree = Expr.const(Name("Tree"))

  /** `Box : Type → Type` with `Box.mk : (α : Type) → α → Box α`. */
  private val boxDecl =
    val alpha = local("α", tpe)
    val value = local("value", alpha)
    val mk = Expr.pis(Vector(alpha, value), App(box, alpha))
    val family = InductiveType(Name("Box"), arrow(tpe, tpe), List(Name("Box", "mk") -> mk))
    InductiveDecl(Nil, 1, List(family))

  /** `Neg : Type → Type` with `Neg.mk : (α : Type) → (α → α) → Neg α`, which uses its parameter to
    * the left of an arrow.
    */
  private val negDecl =
    val alpha = local("α", tpe)
    val mk =
      Expr.pis(Vector(alpha), arrow(arrow(alpha, alpha), App(Expr.const(Name("Neg")), alpha)))
    val family = InductiveType(Name("Neg"), arrow(tpe, tpe), List(Name("Neg", "mk") -> mk))
    InductiveDecl(Nil, 1, List(family))

  /** `Tree : Type` with `Tree.node : node`. */
  private def treeOf(node: Expr) =
    InductiveDecl(
      Nil,
      0,
      List(InductiveType(Name("Tree"), tpe, List(Name("Tree", "node") -> node)))
    )

  /** `Tree.node : field → Tree`. Choosing `Box Tree` as the field introduces nesting. */
  private def treeDecl(field: Expr = App(box, tree)) = treeOf(arrow(field, tree))

  private def generated(
      env: Stated,
      decl: InductiveDecl
  ): Check[List[Constant]] =
    Checker.run(env, decl.levelParams)(Inductive.constants(decl))

  /** Apply `stated` to the generated constants to simulate an edited export. */
  private def declared(decl: InductiveDecl, stated: Constant => Constant = identity): Stated =
    generated(Stated.empty, decl)
      .map(_.map(stated))
      .flatMap(Stated.empty.declare) match
      case Right(env)  => env
      case Left(error) => fail(s"${decl.types.map(_.name)} is not valid: $error")

  private def withBox(stated: Constant => Constant = identity): Stated = declared(boxDecl, stated)

  /** The last binder in the recursor type binds the major premise. */
  private def majorPremise(rec: Constant): Expr =
    @tailrec def last(e: Expr): Expr = e match
      case Pi(_, _, body @ Pi(_, _, _)) => last(body)
      case Pi(_, domain, _)             => domain
      case other                        => other
    last(rec.sig.tpe)

  private def mentionsReserved(c: Constant): Boolean =
    def reserved(e: Expr) = e.exists:
      case Const(Name.Str(Name.Str(Name.Anonymous, "_nested"), _), _) => true
      case _                                                          => false
    c match
      case rec: Constant.Recursor => reserved(rec.sig.tpe) || rec.rules.exists(r => reserved(r.rhs))
      case other                  => reserved(other.sig.tpe)

  test("a nested type gets a recursor for each occurrence, and no auxiliary type remains"):
    generated(withBox(), treeDecl()) match
      case Right(constants) =>
        val names =
          List(Name("Tree"), Name("Tree", "node"), Name("Tree", "rec"), Name("Tree", "rec_1"))
        assertEquals(constants.map(_.name), names)
        assert(!constants.exists(mentionsReserved))
        val numNested = constants.collect { case tpe: Constant.Inductive => tpe.numNested }
        assertEquals(numNested, List(1))
      case Left(error) => fail(s"Tree is not valid: $error")

  test("an occurrence is numbered in the order Lean finds it, and equal occurrences share one"):
    // Tree.node : Box (Box Tree) → Box Tree → Tree. The second field and the first auxiliary
    // constructor both need the same copy of Box Tree.
    val boxTree = App(box, tree)
    generated(withBox(), treeOf(arrow(App(box, boxTree), arrow(boxTree, tree)))) match
      case Right(constants) =>
        val majors = constants.collect { case rec: Constant.Recursor =>
          rec.name -> majorPremise(rec)
        }
        val expected = List(
          Name("Tree", "rec") -> tree,
          Name("Tree", "rec_1") -> App(box, boxTree),
          Name("Tree", "rec_2") -> boxTree
        )
        assertEquals(majors, expected)
      case Left(error) => fail(s"Tree is not valid: $error")

  test("the parameters of a nested occurrence may not depend on bound variables"):
    // `Tree.node : (β : Prop) → Box (β → Tree) → Tree`.
    val beta = local("β", Prop)
    val node = Expr.pis(Vector(beta), arrow(App(box, arrow(beta, tree)), tree))
    generated(withBox(), treeOf(node)) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Box"))
      case other                                       => fail(s"unexpected: $other")

  test("a type nested in another occurs only positively in that type's constructors"):
    // In Tree.node : Neg Tree → Tree, the specialised Neg.mk takes a Tree → Tree.
    val nested = generated(declared(negDecl), treeDecl(App(Expr.const(Name("Neg")), tree)))
    assertEquals(
      nested,
      Left(
        KernelError.InvalidInductive(
          Name("_nested", "Neg_1", "mk"),
          "a type being declared occurs to the left of an arrow in a field"
        )
      )
    )

  test("the type nested in must be among the types declared with it"):
    val alone = withBox:
      case tpe: Constant.Inductive => tpe.copy(all = Nil)
      case other                   => other
    generated(alone, treeDecl()) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Box"))
      case other                                       => fail(s"unexpected: $other")

  test("the type nested in is used at as many universe levels as it has parameters"):
    val atOneLevel = App(Const(Name("Box"), List(Level.Zero)), tree)
    assertEquals(
      generated(withBox(), treeDecl(atOneLevel)),
      Left(KernelError.WrongLevelCount(Name("Box"), 0, 1))
    )

  test("a declaration may not mention a name kept for auxiliary types"):
    val reserved = Expr.const(Name("_nested", "Box_1"))
    generated(withBox(), treeDecl(reserved)) match
      case Left(KernelError.InvalidInductive(name, _)) => assertEquals(name, Name("Tree"))
      case other                                       => fail(s"unexpected: $other")
end NestedSuite
