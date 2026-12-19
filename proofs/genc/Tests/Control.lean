/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC
open GenC.TailRec.Control

#print axioms GenC.TailRec.Control.checkChanges_sound

def source := include_str "StructInlining.genc"
def after := include_str "TailRecElim.genc"
def effects := include_str "effects/StructInlining.genc"
def target := include_str "effects/TailRecElim.genc"

private def rejected (a b : String) : IO Unit := do
  if (checkChanges a b).toOption.isSome then throw (IO.userError "accepted invalid rewrite")

private def exampleWith (stage body : String) :=
  s!"(stainless-genc 1 {stage} (Prog () ((FunDef \"f\" (PrimitiveType (Int32Type)) () () (FunBodyAST {body}) false false)) ()))"

def main : IO Unit := do
  let [.mk _ _ _ _ (.guarded _)] ← IO.ofExcept (checkChanges source after)
    | throw (IO.userError "missing guarded loop")
  let ps ← IO.ofExcept (checkChanges effects target)
  unless ps.length == 2 do throw (IO.userError "missing effectful functions")
  rejected after source
  for (a,b) in [("(GreaterThan)", "(GreaterEquals)"), ("\"acc_0_0\"", "\"n_0_0\""),
      ("\"n_0\"", "\"n\""), ("(Minus)", "(Plus)"), ("(Int32Lit 1)", "(Int32Lit 2)")] do
    rejected source (after.replace a b)
  for (a,b) in [("(Goto \"label_0\")", "(Continue)"), ("(Goto \"label_0\")", "(Goto \"other\")"),
      ("(Labeled \"label_0\"", "(Labeled \"other\""), ("(Times)", "(Minus)"),
      ("(Assign (ArrayAccess", "(BinOp (Equals) (ArrayAccess")] do
    rejected effects (target.replace a b)

  -- An initialized local forwards its value, even with a dead suffix.
  let x := "(ValDef \"x\" (PrimitiveType (Int32Type)) false)"
  let e := "(Lit (Int32Lit 7))"
  let body := s!"(Block ((Decl {x} ({e})) (Return (Binding {x})) (Return (Lit (Int32Lit 9)))))"
  let a := exampleWith "StructInlining" body
  let b := exampleWith "TailRecElim" s!"(Block ((Return {e})))"
  let [.mk _ _ _ _ (.plain _)] ← IO.ofExcept (checkChanges a b)
    | throw (IO.userError "missing simplified function")
  rejected (a.replace s!"({e})" "()") b
  rejected a (b.replace "Int32Lit 7" "Int32Lit 9")
