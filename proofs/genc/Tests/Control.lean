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

/-- Run the same in-place computations as TailEffects.c on the actual
    executable projection. Only the original buffer escapes each call. -/
private def checkEffects (text : String) : IO Unit := do
  let ir ← IO.ofExcept (GenC.read text)
  let code ← IO.ofExcept (GenC.project ir)
  for n in [:16] do
    let args : List GenC.Value := [.int n, .buffer 0 1]
    let mut state : GenC.Store := { memory := #[.int 1] }
    let mut expected : Int := 1
    for i in [:n] do expected := 2 * expected + (n - i : Nat)
    for fn in ["update", "single", "nested"] do
      if fn == "single" then
        for i in [:n+1] do
          if i % 2 == 0 then expected := expected + i
      if fn == "nested" then expected := expected + n * (n+1) / 2
      let (result, final) := GenC.execute code 1024 fn args state
      let value := if fn == "update" then GenC.Value.unit else .int expected
      unless result.toOption == some value && final.memory[0]? == some (.int expected) do
        throw (IO.userError s!"{repr ir.stage} {fn}({n}) gave {repr result}, cell {repr final.memory[0]?}")
      state := final

def main : IO Unit := do
  checkEffects effects
  checkEffects target
  let [.mk _ _ _ _ (.guarded _)] ← IO.ofExcept (checkChanges source after)
    | throw (IO.userError "missing guarded loop")
  let ps ← IO.ofExcept (checkChanges effects target)
  unless ps.length == 3 do throw (IO.userError "missing effectful functions")
  rejected after source
  for (a,b) in [("(GreaterThan)", "(GreaterEquals)"), ("\"acc_0_0\"", "\"n_0_0\""),
      ("\"n_0\"", "\"n\""), ("(Minus)", "(Plus)"), ("(Int32Lit 1)", "(Int32Lit 2)")] do
    rejected source (after.replace a b)
  for (a,b) in [("(Goto \"label_0\")", "(Continue)"), ("(Goto \"label_0\")", "(Goto \"other\")"),
      ("(Labeled \"label_0\"", "(Labeled \"other\""), ("(Times)", "(Minus)"),
      ("(Break)", "(Continue)"), ("(BoolLit false)", "(BoolLit true)"),
      ("(BoolLit true))) (Break)", "(BoolLit false))) (Break)"),
      ("(Continue)", "(Break)"), ("(Assign (ArrayAccess", "(BinOp (Equals) (ArrayAccess")] do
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

  -- Add a capture to the same pair. Replacing the identity capture by a
  -- different variable must invalidate the restart even with equal types.
  let int := "(PrimitiveType (Int32Type))"
  let capture := s!"(ValDef \"captured\" {int} false)"
  let signature := s!"(FunDef \"accumulate\" {int} ()"
  let withCapture := s!"(FunDef \"accumulate\" {int} ({capture})"
  let self := "(App (FunVal \"accumulate\") ()"
  let selfWith := s!"(App (FunVal \"accumulate\") ((Binding {capture}))"
  let withN := s!"(App (FunVal \"accumulate\") ((Binding (ValDef \"n\" {int} false)))"
  let addCapture := fun (text : String) =>
    ((text.replace signature withCapture).replace (self ++ " ((Binding") (withN ++ " ((Binding")).replace self selfWith
  let sir := addCapture source
  let tir := addCapture after
  let [_] ← IO.ofExcept (checkChanges sir tir) | throw (IO.userError "capture rejected")
  rejected (sir.replace selfWith withN) tir

  -- Both slots have type Int. A type check alone cannot detect swapped
  -- sources or copying into the working registers in the wrong order.
  let write := fun (reg tmp : String) =>
    s!"(Assign (Binding (ValDef \"{reg}\" {int} true)) (Binding (ValDef \"{tmp}\" {int} false)))"
  let first := write "n_0" "n_0_0"
  let second := write "acc_0" "acc_0_0"
  rejected source (after.replace first (write "n_0" "acc_0_0"))
  rejected source (after.replace (first ++ " " ++ second) (second ++ " " ++ first))
