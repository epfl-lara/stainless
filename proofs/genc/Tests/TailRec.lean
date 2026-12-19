/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC

open GenC GenC.TailRec

#print axioms GenC.TailRec.checkSnapshots_sound
#print axioms GenC.TailRec.Control.correct

def before := include_str "StructInlining.genc"
def after := include_str "legacy/TailRecElim.genc"

private def accepts (a b : String) :=
  (checkSnapshots "accumulate" a b).toOption.isSome

#guard accepts before after
#guard !accepts after before
#guard !accepts before (after.replace "(Continue)" "(Break)")
#guard !accepts before (after.replace "(Minus)" "(Plus)")
#guard !accepts before (after.replace "\"acc_0_0\"" "\"n_0_0\"")
#guard !accepts before (after.replace "\"n_0\"" "\"acc\"")
#guard !accepts before (after.replace "(Return (Binding (ValDef \"acc_0\"" "(Return (Binding (ValDef \"n_0\"")

def main : IO Unit := do
  let sir ← IO.ofExcept (snapshot .structInlining before)
  let tir ← IO.ofExcept (snapshot .tailRecElim after)
  let some r := discover (identifier "accumulate") sir tir | throw (IO.userError "missing witness")
  unless check r sir tir do throw (IO.userError "rejected valid pair")
  let .block [a,b,.loop test (.ite cond finish (.block [d1,d2,w1,w2,jump]))] := r.tir.body
    | throw (IO.userError "expected the staged two-parameter update")
  -- Writing n before evaluating acc + n changes the meaning of this example.
  let broken := Expr.block [a,b,.loop test (.ite cond finish (.block [d1,w1,d2,w2,jump]))]
  let bad := { tir with functions := [{ r.tir with body := broken }] }
  if validateCall "accumulate" sir bad then throw (IO.userError "accepted interleaved update")
  for (p,q) in [(5,7),(0,0),(-1,4),(30,0)] do
    let a := (execute sir 256 "accumulate" [.int p,.int q]).1
    let b := (execute tir 256 "accumulate" [.int p,.int q]).1
    unless a.toOption.isSome && a.toOption == b.toOption do throw (IO.userError "execution mismatch")
