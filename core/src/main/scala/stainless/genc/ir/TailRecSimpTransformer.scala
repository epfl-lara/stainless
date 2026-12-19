/* Copyright 2009-2026 EPFL, Lausanne */

package stainless
package genc
package ir

import IRs.SIR

// Lean: proofs/genc/GenC/TailRec/Control.lean, the return and local forwarding rules.
// Validate from the SIR *before* simplification, including functions without recursion.
final class TailRecSimpTransformer extends Transformer(SIR, SIR) with NoEnv {
  import from._

  override protected def recImpl(expr: Expr)(using Env): (Expr, Env) = expr match {
    case Block(stmts) =>
      // A direct return cuts off this block. Consume a declaration and its
      // return together only when there is a value to forward.
      val (before, rest) = stmts.span(!_.isInstanceOf[Return])
      val live = (before.lastOption, rest.headOption) match {
        case (Some(Decl(id, Some(rhs))), Some(Return(Binding(retId)))) if id == retId =>
          before.init :+ Return(rhs)
        case _ => before ++ rest.take(1)
      }
      buildBlock(live.map(rec)) -> ()
    case _ => super.recImpl(expr)
  }
}
