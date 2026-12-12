/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package verification

import org.scalatest.funsuite.AnyFunSuite
import TypeCheckerUtils.StainlessVC

/** Checks that the TypeChecker emits no VC for an expression annotated with `DropVCs`. */
class UncheckedExprSuite extends AnyFunSuite {
  import stainless.trees._

  val ctx: inox.Context = inox.Context.empty

  // sealed trait Shape; case class Square(side: Int) extends Shape
  val shapeId = FreshIdentifier("Shape")
  val squareId = FreshIdentifier("Square")
  val shapeSort = new ADTSort(shapeId, Seq(), Seq(
    new ADTConstructor(squareId, shapeId, Seq(ValDef.fresh("side", Int32Type())))
  ), Seq())
  val shape = ADTType(shapeId, Seq())
  // The type `Square`, as Stainless encodes it
  val square = {
    val v = ValDef.fresh("v", shape)
    RefinementType(v, IsConstructor(v.toVariable, squareId))
  }

  /** The VCs of `def f(n: Int): Shape = { val g: Int => Square = value; g(n) }`. */
  def vcs(value: Expr): Seq[StainlessVC] = {
    val n = ValDef.fresh("n", Int32Type())
    val g = ValDef.fresh("g", FunctionType(Seq(Int32Type()), square))
    val f = new FunDef(FreshIdentifier("f"), Seq(), Seq(n), shape,
      Let(g, value, Application(g.toVariable, Seq(n.toVariable))), Seq())
    val program = inox.Program(stainless.trees)(NoSymbols.withSorts(Seq(shapeSort)).withFunctions(Seq(f)))
    TypeChecker(program, ctx).checkType(Seq(f.id))
  }

  // c => Square(c)
  val makeSquare = {
    val c = ValDef.fresh("c", Int32Type())
    Lambda(Seq(c), ADT(squareId, Seq(), Seq(c.toVariable)))
  }

  test("An unchecked lambda gets no VC, although its inferred type `Int => Shape` is less precise than its expected type") {
    val result = vcs(Annotated(makeSquare, Seq(DropVCs)))
    assert(result.isEmpty, result.map(vc => s"${vc.kind}: ${vc.condition.asString(using PrinterOptions())}"))
  }

  test("A checked lambda is checked against its expected type") {
    assert(vcs(makeSquare).nonEmpty)
  }
}
