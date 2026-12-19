package stainless
package genc
package ir

import inox.collections.*

import PrimitiveTypes.{ PrimitiveType => PT, _ } // For desambiguation
import Literals._
import Operators._
import IRs._
import scala.collection.mutable

final class TailRecTransformer(val ctx: inox.Context) extends Transformer(SIR, TIR) with NoEnv {
  import from._

  private given givenDebugSection: DebugSectionGenC.type = DebugSectionGenC

  private given printer.Context = printer.Context(0)

  /**
    * If the function returns Unit type and the last one statement is a recursive call,
    * put the recursive call in a return statement.
    * 
    * Example:
    * def countDown(n: Int): Unit =
    *   if (n == 0) return
    *   countDown(n - 1)
    * 
    * ==>
    *
    * def countDown(n: Int): Unit =
    *   if (n == 0) return
    *   return countDown(n - 1)
    */
  private def putTailRecursiveUnitCallInReturn(fd: FunDef): FunDef = {
    def go(expr: Expr): Expr = expr match {
      case Block(stmts) if stmts.nonEmpty =>
        Block(stmts.init :+ go(stmts.last))
      case IfElse(cond, thenn, elze) =>
        IfElse(cond, go(thenn), go(elze))
      case app @ App(FunVal(calledFd), _, _) if calledFd.id == fd.id =>
        Return(app)
      case _ => expr
    }
    fd.body match {
      case FunBodyAST(expr) if fd.returnType.isUnitType =>
        fd.copy(body = FunBodyAST(go(expr)))
      case _ => fd
    }
  }

  private def isTailRecursive(fd: FunDef): Boolean = {
    var functionRefs = mutable.ListBuffer.empty[FunDef]
    val functionRefVisitor = new ir.Visitor(from) {
      override protected def visit(expr: Expr): Unit = expr match {
        case FunVal(fd) => functionRefs += fd
        case _ =>
      }
    }
    var tailFunctionRefs = mutable.ListBuffer.empty[FunDef]
    val tailRecCallVisitor = new ir.Visitor(from) {
      override protected def visit(expr: Expr): Unit = expr match {
        case Return(App(FunVal(fdcall), _, _)) => tailFunctionRefs += fdcall

        case _ =>
      }
    }
    functionRefVisitor(fd)
    tailRecCallVisitor(fd)
    functionRefs.contains(fd) && functionRefs.filter(_ == fd).size == tailFunctionRefs.filter(_ == fd).size
  }

  /** Rewrites a tail-recursive function into a `while (true)` loop.
    *
    * Example:
    * {{{
    * def fib(n: Int, i: Int = 0, j: Int = 1): Int =
    *   if (n == 0)
    *     return i
    *   else
    *     return fib(n-1, j, i+j)
    *
    * ==>
    *
    * def fib(n: Int, i: Int = 0, j: Int = 1): Int = {
    *   var n$ = n
    *   var i$ = i
    *   var j$ = j
    *   while (true) {
    *     if (n$ == 0) {
    *       return i$
    *     } else {
    *       val n$1 = n$ - 1
    *       val i$1 = j$
    *       val j$1 = i$ + j$
    *       n$ = n$1
    *       i$ = i$1
    *       j$ = j$1
    *       continue
    *     }
    *   }
    * }
    * }}}
    *
    * Steps:
    *  - Create a new variable for each parameter of the function.
    *  - Replace existing parameter references with the new variables.
    *  - Replace each recursive return with assignments to the new variables and a jump to the next
    *    iteration: a `continue`, or a `goto` to a label put before the loop when the call is inside
    *    a nested loop, where a `continue` would restart that nested loop instead.
    *  - For a Unit function, end the loop body with a `return`, so that a base case that reaches the
    *    end of the body leaves the function. Non-Unit functions need none: the Normaliser puts a
    *    `return` at the end of every path of their bodies.
    */
  // Lean: proofs/genc/GenC/TailRec/Rewrite.lean (Rewrite.tir and target).
  // The projection is checked against actual output in proofs/genc/Tests/tailrec.sh.
  private def rewriteToALoop(fd: FunDef): FunDef = fd.body match {
    case FunBodyAST(body) =>
      val newParams = fd.params.map(p => ValDef(freshNames(p.id), p.typ, isVar = true))
      val newParamMap = fd.params.zip(newParams).toOrderedMap
      lazy val labelName = freshNames("label")
      val bodyWithNewParams = replaceBindings(newParamMap, body)
      val declarations = newParamMap.toList.map { case (old, nw) => Decl(nw, Some(Binding(old))) }
      val (newBody, usesLabel) = replaceRecursiveCalls(fd, bodyWithNewParams, newParams.toList, labelName)
      val loopBody =
        if fd.returnType.isUnitType then buildBlock(Seq(newBody, Return(Lit(UnitLit))))
        else newBody
      val loop = While(True, loopBody)
      val labelledLoop = if usesLabel then Labeled(labelName, loop) else loop
      FunDef(fd.id, fd.returnType, fd.ctx, fd.params, FunBodyAST(Block(declarations :+ labelledLoop)), fd.isExported, fd.isPure)
    case _ => fd
  }

  /** Replaces the recursive returns in `body` with assignments to `valdefs` followed by a jump to the
    * next iteration of the loop that `rewriteToALoop` puts around `body`. Returns the new body and
    * whether one of the jumps is a `goto labelName`.
    */
  // Lean: run_restart in proofs/genc/GenC/TailRec/Rewrite.lean proves the
  // Continue case. The nested-loop Goto case is outside the certificate.
  private def replaceRecursiveCalls(fd: FunDef, body: Expr, valdefs: List[ValDef], labelName: => String): (Expr, Boolean) = {
    var usesLabel = false
    val replacer = new Transformer(from, from) {
      /** Whether the expression is inside a loop of `body`, to which a `continue` would apply. */
      type Env = Boolean
      val Ø = false

      override def recImpl(e: Expr)(using inNestedLoop: Env): (Expr, Env) = e match {
        case While(cond, loopBody) =>
          While(this.rec(cond), this.rec(loopBody)(using true)) -> inNestedLoop
        case Return(App(FunVal(fdcall), _, args)) if fdcall == fd && args.length == valdefs.length =>
          val tmpValDefs = valdefs.map(vd => ValDef(freshNames(vd.id), vd.typ, isVar = false))
          val tmpDecls = tmpValDefs.zip(args).map { case (vd, arg) => Decl(vd, Some(arg)) }
          val valdefAssign = valdefs.zip(tmpValDefs).map { case (vd, tmp) => Assign(Binding(vd), Binding(tmp)) }
          val jump =
            if inNestedLoop then
              usesLabel = true
              Goto(labelName)
            else Continue
          Block(tmpDecls ++ valdefAssign :+ jump) -> inNestedLoop
        case Return(App(FunVal(fdcall), _, _)) if fdcall == fd && fd.returnType.isUnitType =>
          Return(Lit(UnitLit)) -> inNestedLoop
        case _ =>
          super.recImpl(e)
      }
    }
    val newBody = replacer(body)
    (newBody, usesLabel)
  }

  /* Replace the bindings in the function body with the mapped variables */
  // Lean: Term.emit and Computes.eval_emit in proofs/genc/GenC/TailRec/Rewrite.lean.
  private def replaceBindings(mapping: Map[ValDef, ValDef], funBody: Expr): Expr = {
    val replacer = new Transformer(from, from) with NoEnv {
      // Only the bindings: the fields of a class are ValDefs too, and one may be equal to a parameter
      override protected def recImpl(e: Expr)(using Env): (to.Expr, Env) = e match {
        case Binding(vd) if mapping.contains(vd) => Binding(mapping(vd)) -> ()
        case _ => super.recImpl(e)
      }
    }
    replacer(funBody)
  }

  private def replaceWithNewFuns(prog: Prog, newFdsMap: Map[FunDef, FunDef]): Prog = {
    val replacer = new Transformer(from, from) with NoEnv {
      override protected def recImpl(fd: FunDef)(using Env): FunDef =
        super.recImpl(newFdsMap.getOrElse(fd, fd))
      }
      replacer(prog)
  }

  override protected def rec(prog: from.Prog)(using Unit): to.Prog = {
    // The variables and the labels of the loops get names that the program does not use
    freshNames.reserve(prog)
    super.rec {
      val newFdsMap = prog.functions.map { fd => 
        val fdWithTailRecUnitInReturn = putTailRecursiveUnitCallInReturn(fd)
        if isTailRecursive(fdWithTailRecUnitInReturn) then
          val fdRewrittenToLoop = rewriteToALoop(fdWithTailRecUnitInReturn)
          // val irPrinter = IRPrinter(SIR)
          // print(irPrinter.apply(newFd)(using irPrinter.Context(0)))
          fd -> fdRewrittenToLoop
        else
          fd -> fdWithTailRecUnitInReturn
      }.toOrderedMap
      val newProg = Prog(prog.decls, newFdsMap.values.toSeq, prog.classes)
      replaceWithNewFuns(newProg, newFdsMap)
    }
  }

  private val freshNames = new FreshNames[from.type](from)
}
