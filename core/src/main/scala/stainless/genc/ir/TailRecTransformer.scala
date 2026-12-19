package stainless
package genc
package ir

import inox.collections.*

import PrimitiveTypes.BoolType
import Literals._
import Operators._
import IRs._

final class TailRecTransformer(val ctx: inox.Context) extends Transformer(SIR, TIR) with NoEnv {
  import from._

  /** A Unit call may omit the return only at the end of the function.
    * GenC.TailRec.Control.eligible tracks that position through branches
    * and blocks. Run.lower proves the discarded result case.
    */
  private def putTailRecursiveUnitCallInReturn(fd: FunDef): FunDef = {
    def go(expr: Expr): Expr = expr match {
      case Block(stmts) if stmts.nonEmpty =>
        Block(stmts.init :+ go(stmts.last))
      case If(cond, thenn) => If(cond, go(thenn))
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
    // Only count references in this body. Following a FunVal can mistake
    // mutual recursion for a direct self call. The loop reuses its context,
    // so only identity captures can be omitted at a restart.
    var refs = 0
    var tails = 0
    val captures = fd.ctx.map(Binding(_))
    val calls = new ir.Visitor(from) {
      override protected def followFunVals = false

      override protected def visit(expr: Expr): Unit = expr match {
        case FunVal(callee) if callee == fd => refs += 1
        case Return(App(FunVal(callee), extra, args))
            if callee == fd && extra == captures && args.size == fd.params.size =>
          tails += 1
        case _ => ()
      }
    }
    calls(fd)
    tails > 0 && refs == tails
  }

  /** Prefer a guarded while when one arm finishes and the other ends with
    * a restart. The guard stays at the original evaluation point, before
    * any effects of the recursive arm. See GenC/TailRec/Guarded.lean.
    */
  private def guardedLoop(body: Expr, unit: Boolean): Option[Seq[Expr]] = {
    def negate(e: Expr): Expr = e match {
      case BinOp(Equals, a, b) => BinOp(NotEquals, a, b)
      case BinOp(NotEquals, a, b) => BinOp(Equals, a, b)
      case BinOp(LessThan, a, b) => BinOp(GreaterEquals, a, b)
      case BinOp(GreaterEquals, a, b) => BinOp(LessThan, a, b)
      case BinOp(LessEquals, a, b) => BinOp(GreaterThan, a, b)
      case BinOp(GreaterThan, a, b) => BinOp(LessEquals, a, b)
      case UnOp(Not, arg) => arg
      case _ => UnOp(Not, e)
    }

    // At the end of an iteration a continue is redundant in either
    // branch. Keep real exits. Reject paths with a Unit fall-through,
    // since those must leave the function rather than start another step.
    def iteration(e: Expr): Option[Expr] = e match {
      case ret: Return => Some(ret)
      case IfElse(test, yes, no) =>
        for (a <- iteration(yes); b <- iteration(no)) yield IfElse(test, a, b)
      case Block(stmts) if stmts.init.forall {
        case _: If | _: IfElse | _: While | _: Return | _: Labeled | _: Goto | Break | Continue => false
        case _ => true
      } =>
        if stmts.last == Continue then Option.when(stmts.size > 1)(Block(stmts.init))
        else iteration(stmts.last).map(last => buildBlock(stmts.init :+ last))
      case _ => None
    }

    def build(cond: Expr, step: Expr, base: Expr): Option[Seq[Expr]] = {
      val exit = base match {
        case Lit(UnitLit) | Return(Lit(UnitLit)) if unit => Some(Seq.empty)
        case ret: Return => Some(Seq(ret))
        case _ => None
      }
      for (suffix <- exit; body <- iteration(step)) yield While(cond, body) +: suffix
    }

    body match {
      case IfElse(cond, yes, no) =>
        build(cond, yes, no).orElse(build(negate(cond), no, yes))
      case If(cond, yes) if unit => build(cond, yes, Lit(UnitLit))
      case Block(If(cond, ret: Return) +: rest) if rest.nonEmpty =>
        build(negate(cond), Block(rest), ret)
      case Block(IfElse(cond, ret: Return, Lit(UnitLit)) +: rest) if rest.nonEmpty =>
        build(negate(cond), Block(rest), ret)
      case _ => None
    }
  }

  // Lean: proofs/genc/GenC/TailRec/{Lower,Correct,Guarded}.lean.
  // The projection is checked against actual output in proofs/genc/Tests/tailrec.sh.
  private def rewriteToALoop(fd: FunDef): FunDef = fd.body match {
    case FunBodyAST(body) =>
      val newParams = fd.params.map(p => ValDef(freshNames(p.id), p.typ, isVar = true))
      val newParamMap = fd.params.zip(newParams).toOrderedMap
      lazy val labelName = freshNames("label")
      val bodyWithNewParams = replaceBindings(newParamMap, body)
      val declarations = newParamMap.toList.map { case (old, nw) => Decl(nw, Some(Binding(old))) }
      val (newBody, usesLabel) = replaceRecursiveCalls(fd, bodyWithNewParams, newParams.toList, labelName)
      val unit = fd.returnType.isUnitType
      val loop = (if usesLabel then None else guardedLoop(newBody, unit)).getOrElse {
        // Multiple exits or restarts. A Unit path that falls through must
        // leave the function instead of starting a new iteration.
        val loopBody = if unit then buildBlock(Seq(newBody, Return(Lit(UnitLit)))) else newBody
        val loop = While(True, loopBody)
        Seq(if usesLabel then Labeled(labelName, loop) else loop)
      }
      fd.copy(body = FunBodyAST(Block(declarations ++ loop)))
    case _ => fd
  }

  /** Replaces the recursive returns in `body` with assignments to `valdefs` followed by a jump to the
    * next iteration of the loop that `rewriteToALoop` puts around `body`. Returns the new body and
    * whether one of the jumps is a `goto labelName`.
    */
  // Lean: Control.Run.marked, Lower.lean (Run.lower), Correct.lean (correct).
  private def replaceRecursiveCalls(fd: FunDef, body: Expr, valdefs: List[ValDef], labelName: => String): (Expr, Boolean) = {
    var usesLabel = false

    // A single intervening loop can exit with a flag and test it just
    // after the loop. Keep the labelled jump for deeper nesting, where a
    // chain of flags would require a test at every intervening loop.
    final class InnerLoop {
      lazy val restart = ValDef(freshNames("restart"), PrimitiveType(BoolType), isVar = true)
      var used = false
    }

    val replacer = new Transformer(from, from) {
      type Env = List[InnerLoop]
      val Ø = Nil

      override def recImpl(e: Expr)(using loops: Env): (Expr, Env) = e match {
        case fun: FunVal => fun -> loops
        case While(cond, loopBody) =>
          val inner = new InnerLoop
          val loop = While(this.rec(cond), this.rec(loopBody)(using inner :: loops))
          if inner.used then
            Block(Seq(Decl(inner.restart, Some(False)), loop, If(Binding(inner.restart), Continue))) -> loops
          else loop -> loops
        case Return(App(FunVal(fdcall), _, args)) if fdcall == fd && args.length == valdefs.length =>
          val tmpValDefs = valdefs.map(vd => ValDef(freshNames(vd.id), vd.typ, isVar = false))
          val tmpDecls = tmpValDefs.zip(args).map { case (vd, arg) => Decl(vd, Some(arg)) }
          val valdefAssign = valdefs.zip(tmpValDefs).map { case (vd, tmp) => Assign(Binding(vd), Binding(tmp)) }
          val jump = loops match {
            case Nil => List(Continue)
            case inner :: Nil =>
              inner.used = true
              List(Assign(Binding(inner.restart), True), Break)
            case _ =>
              usesLabel = true
              List(Goto(labelName))
          }
          Block(tmpDecls ++ valdefAssign ++ jump) -> loops
        case _ =>
          super.recImpl(e)
      }
    }
    val newBody = replacer(body)
    (newBody, usesLabel)
  }

  /* Replace the bindings in the function body with the mapped variables */
  // Lean: norm in proofs/genc/GenC/TailRec/Project.lean, and the
  // executable fragment's Computes.eval_emit in Rewrite.lean.
  private def replaceBindings(mapping: Map[ValDef, ValDef], funBody: Expr): Expr = {
    val replacer = new Transformer(from, from) with NoEnv {
      // Only the bindings: the fields of a class are ValDefs too, and one may be equal to a parameter
      override protected def recImpl(e: Expr)(using Env): (to.Expr, Env) = e match {
        case fun: FunVal => fun -> ()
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
        val candidate = putTailRecursiveUnitCallInReturn(fd)
        fd -> (if isTailRecursive(candidate) then rewriteToALoop(candidate) else fd)
      }.toOrderedMap
      val newProg = Prog(prog.decls, newFdsMap.values.toSeq, prog.classes)
      replaceWithNewFuns(newProg, newFdsMap)
    }
  }

  private val freshNames = new FreshNames[from.type](from)
}
