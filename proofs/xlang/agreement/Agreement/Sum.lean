/- Copyright 2009-2026 EPFL, Lausanne -/
import Agreement.Core

namespace XLang.Example
open Core Stainless

def sum : Fun :=
  let n := Expr.var "i!4"
  let zero := Expr.lit (.int 0)
  let previous := Expr.call "i!2" [.bin .sub n (.lit (.int 1))]
  let body := Expr.ite (.bin .le n zero) zero (.bin .add n previous)
  ⟨"i!2", ["i!4"], .ensuring (.require (.bin .ge n zero) body)
    "i!5" (.bin .ge (.var "i!5") n)⟩

/-- Test that the projected body used in the proof is the one read from Scala. -/
def fixture := read (include_str "../../Tests/Sum.xlang")
#guard ((fixture.bind fun p => link p "sum").toOption == some ([sum], "i!2"))

def total : Nat → Int
  | 0 => 0
  | n+1 => (↑(n+1) : Int) + total n

theorem total_pos (n : Nat) : 0 ≤ total n := by
  induction n <;> rw [total] <;> omega

private theorem enter (n fuel : Nat) :
    run [sum] (fuel+1) "i!2" [.int n] =
    eval (run [sum] fuel) [("i!4", .int n)] sum.body := by
  rw [run]
  rfl

set_option maxHeartbeats 800000 in
theorem eval_sum (n : Nat) :
    run [sum] (n+1) "i!2" [.int n] = .ok (.int (total n)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enter]
    have h := total_pos n
    have pre : 0 ≤ (n : Int) + 1 := by omega
    have post : (n : Int) + 1 ≤ (n : Int) + 1 + total n := by omega
    simp only [sum] at ih ⊢
    simp [eval, evalArgs, lookup, Result.next, truth, binary, total, ih, pre, post]

theorem stainless_sum (O : Semantics.Oracle) (g : Bool) (n : Nat) :
    Semantics.call O (Agreement.program [sum]) g (↑(n+1)) "i!2" [] []
      [.IntV n] = .Ok (.IntV (total n)) := by
  have h := Agreement.run_eq O (n+1) (g := g) [sum] "i!2" [.int n]
  rw [eval_sum] at h
  exact h

/-- The only hypothesis about a snapshot is the value of its projection.
The checked-in fixture exercises that condition in the guard above. -/
theorem snapshot_sum (p : Program) (h : link p "sum" = .ok ([sum], "i!2")) (n : Nat) :
    execute p "sum" [.int n] (n+1) = .ok (.ok (.int (total n))) := by
  rw [execute, h]
  change Except.ok (run [sum] (n+1) "i!2" [.int n]) = _
  rw [eval_sum]

end XLang.Example
