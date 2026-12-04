/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import org.scalatest.funsuite.AnyFunSuite

/** Checks how `OperandHoisting` binds the receivers and indices of nested collection reads. */
class AssignmentRewriteSuite extends AnyFunSuite {
  import imperative.trees._

  given inox.Context = inox.Context.empty
  given Symbols = NoSymbols

  class Hoisting(override val s: trees.type, override val t: trees.type) extends OperandHoisting(s)(t) {
    def hoistBody(body: Expr)(using Symbols): Expr = {
      val context = TransformerContext(s, t)

      context.Hoister().transform(body)
    }
  }
  class Rewrite(override val s: trees.type, override val t: trees.type) extends AssignmentRewrite(s)(t)
  val hoisting = Hoisting(trees, trees)
  val rewriter = Rewrite(trees, trees)

  val intMatrix = ArrayType(ArrayType(Int32Type()))
  val a = ValDef.fresh("a", intMatrix).toVariable
  val i = ValDef(FreshIdentifier("i"), Int32Type(), Seq(IsVar)).toVariable
  val j = ValDef(FreshIdentifier("j"), Int32Type(), Seq(IsVar)).toVariable
  val k = ValDef.fresh("k", Int32Type()).toVariable

  /** The bindings at the head of `e`, by name, and what they bind in. */
  def peel(e: Expr): (Seq[(String, Expr)], Expr) = e match {
    case Let(vd, value, rest) =>
      val (bindings, body) = peel(rest)

      ((vd.id.name -> value) +: bindings, body)

    case _ =>
      (Seq.empty, e)
  }

  /** The variables of `e`, by name. */
  def names(e: Expr): Set[String] = exprOps.variablesOf(e).map(_.id.name)

  test("The bindings of a row read through a var index enclose the length of the row") {
    val (bindings, body) = peel(hoisting.hoistBody(ArrayLength(ArraySelect(a, i))))

    assert(bindings.map(_._1) == Seq("array", "index"))
    assert(bindings.map(_._2) == Seq(a, i))
    assert(body match {
      case ArrayLength(ArraySelect(_: Variable, _: Variable)) => true
      case _ => false
    }, body)
  }

  test("The bindings of a row read through a var index enclose the read of its cell") {
    val (bindings, body) = peel(hoisting.hoistBody(ArraySelect(ArraySelect(a, i), j)))

    assert(bindings.map(_._1) == Seq("array", "index", "array", "index"))
    assert(bindings.map(_._2).take(2) == Seq(a, i))
    assert(bindings(2)._2 match {
      case ArraySelect(_: Variable, _: Variable) => true
      case _ => false
    }, bindings(2)._2)
    assert(bindings(3)._2 == j)
    assert(body match {
      case ArraySelect(_: Variable, _: Variable) => true
      case _ => false
    }, body)
  }

  test("The bindings of a row read through a var index enclose the read of a cell at a constant index") {
    val (bindings, body) = peel(hoisting.hoistBody(ArraySelect(ArraySelect(a, i), Int32Literal(0))))

    assert(bindings.map(_._1) == Seq("array", "index"))
    assert(body match {
      case ArraySelect(ArraySelect(_: Variable, _: Variable), Int32Literal(0)) => true
      case _ => false
    }, body)
    assert(names(body) == Set("array", "index"))
  }

  test("A read through an immutable index is left unbound") {
    val read = ArraySelect(ArraySelect(a, k), Int32Literal(0))

    assert(hoisting.hoistBody(ArrayLength(read)) == ArrayLength(read))
  }

  test("The heap analysis accepts reads of a row through a var index that it consumes right away") {
    val s = ValDef(FreshIdentifier("s"), Int32Type(), Seq(IsVar))
    val iVd = ValDef(i.id, Int32Type(), Seq(IsVar))
    val loop = While(
      LessThan(i, ArrayLength(a)),
      Block(Seq(
        Assignment(s.toVariable, Plus(s.toVariable, ArrayLength(ArraySelect(a, i)))),
        Assignment(s.toVariable, Plus(s.toVariable, ArraySelect(ArraySelect(a, i), Int32Literal(0))))
      ), Assignment(i, Plus(i, Int32Literal(1)))),
      None, None, Seq.empty
    )
    val body = LetVar(s, Int32Literal(0), LetVar(iVd, Int32Literal(0), Block(Seq(loop), s.toVariable)))
    val fd = new FunDef(FreshIdentifier("f"), Seq.empty, Seq(a.toVal), Int32Type(), body, Seq.empty)

    rewriter.extract(hoisting.extract(NoSymbols.withFunctions(Seq(fd)))._1)
  }
}
