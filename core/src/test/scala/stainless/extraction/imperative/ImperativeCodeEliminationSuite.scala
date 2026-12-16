/* Copyright 2009-2021 EPFL, Lausanne */

package stainless
package extraction
package imperative

import org.scalatest.funsuite.AnyFunSuite

/** Checks the variables that `ImperativeCodeElimination` leaves in scope after `&&`, `||` and `==>`. */
class ImperativeCodeEliminationSuite extends AnyFunSuite {
  import imperative.trees._

  given inox.Context = inox.Context.empty
  given PrinterOptions = PrinterOptions(printUniqueIds = true)

  val elimination = ImperativeCodeElimination(trees)

  val c = ValDef.fresh("c", BooleanType())
  val x = ValDef(FreshIdentifier("x"), IntegerType(), Seq(IsVar))
  val get = LocalFunDef(FreshIdentifier("get"), Seq.empty, Seq.empty, IntegerType(), x.toVariable, Seq.empty)
  val callGet = ApplyLetRec(get.id, Seq.empty, FunctionType(Seq.empty, IntegerType()), Seq.empty, Seq.empty)

  /** `def f(c: Boolean) = { var x = 0; def get = x; if (cond) x = 1; x }`, after ImperativeCodeElimination. */
  def eliminate(cond: Expr): FunDef = {
    val body = LetVar(x, IntegerLiteral(0), LetRec(Seq(get), Block(
      Seq(IfExpr(cond, Assignment(x.toVariable, IntegerLiteral(1)), UnitLiteral())),
      x.toVariable
    )))
    val fd = new FunDef(FreshIdentifier("f"), Seq.empty, Seq(c), IntegerType(), body, Seq.empty)

    elimination.extract(NoSymbols.withFunctions(Seq(fd)))._1.functions(fd.id)
  }

  def assertClosed(fd: FunDef): Unit = {
    val free = exprOps.variablesOf(fd.fullBody) -- fd.params.map(_.toVariable)
    assert(free.isEmpty, s"${free.map(_.asString).mkString(", ")} not defined in\n${fd.asString}")
  }

  test("A local function that reads a var in an operand of && leaves the var defined after it") {
    assertClosed(eliminate(And(Equals(callGet, IntegerLiteral(0)), c.toVariable)))
  }

  test("A local function that reads a var in an operand of || leaves the var defined after it") {
    assertClosed(eliminate(Or(c.toVariable, Equals(callGet, IntegerLiteral(1)))))
  }

  test("A local function that reads a var in an operand of ==> leaves the var defined after it") {
    assertClosed(eliminate(Implies(c.toVariable, Equals(callGet, IntegerLiteral(1)))))
  }
}
