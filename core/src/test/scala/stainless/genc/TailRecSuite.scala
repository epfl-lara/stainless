/* Copyright 2009-2026 EPFL, Lausanne */
package stainless
package genc

import ir.IRs.{SIR, TIR}
import ir.PrimitiveTypes.{Int32Type, UnitType}
import ir.{TailRecSimpTransformer, TailRecTransformer}
import org.scalatest.funsuite.AnyFunSuite

class TailRecSuite extends AnyFunSuite:
  import SIR.*

  private val n = ValDef("n", PrimitiveType(Int32Type), false)
  private val x = n.copy(id = "x")
  private def function(name: String, captures: Seq[ValDef] = Nil) =
    FunDef(name, PrimitiveType(UnitType), captures, Seq(n), null, false, false)

  private def transform(fs: FunDef*) =
    new TailRecTransformer(inox.Context.empty)(Prog(Nil, fs, Nil)).functions.map(_.body)

  test("Forward only an initialized local and discard the suffix after a direct return"):
    val simp = new TailRecSimpTransformer
    val read = Return(Binding(x))
    val decl = Decl(x, None)
    assert(simp(Block(Seq(decl, read, True))) == Block(Seq(decl, read)))
    assert(simp(Block(Seq(Decl(x, Some(Binding(n))), read, True))) == Block(Seq(Return(Binding(n)))))

  test("An invalid arity or a changed capture cannot become a loop or an empty return"):
    val f = function("f", Seq(x))
    for (extra, args) <- Seq((Seq(Binding(x)), Nil), (Seq(Binding(n)), Seq(Binding(n)))) do
      f.body = FunBodyAST(Return(App(f.toVal, extra, args)))
      assert(transform(f).head match
        case TIR.FunBodyAST(TIR.Return(TIR.App(_, es, as))) => es.size == extra.size && as.size == args.size
        case _ => false)

  test("Mutually recursive calls are not direct self calls"):
    val f = function("f")
    val g = function("g")
    f.body = FunBodyAST(Return(App(g.toVal, Nil, Seq(Binding(n)))))
    g.body = FunBodyAST(Return(App(f.toVal, Nil, Seq(Binding(n)))))
    assert(transform(f, g).forall {
      case TIR.FunBodyAST(TIR.Return(TIR.App(_, _, _))) => true
      case _ => false
    })
