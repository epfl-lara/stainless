/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Values

/-!
A signed int32_t arithmetic fragment of the operator mapping in Scala2IR.
The model assumes signed 32-bit arithmetic with no widening. Exclude
out-of-range operands, signed overflow and undefined quotients (including
INT32_MIN % -1). Division truncates toward zero.
-/

namespace XLang.GenC
open Core XLang.Runtime

def fits (x : Int) : Prop := -2147483648 ≤ x ∧ x ≤ 2147483647
instance (x : Int) : Decidable (fits x) := by unfold fits; infer_instance

def checked32 (x : Int) : Option Int := if fits x then some x else none

def cStep (op : Op) (x y : Int) : Option Int :=
  if fits x ∧ fits y then
    match op with
    | .add => checked32 (x+y)
    | .sub => checked32 (x-y)
    | .mul => checked32 (x*y)
    | .div => if y = 0 then none else checked32 (x.tdiv y)
    | .rem => if y = 0 ∨ ¬fits (x.tdiv y) then none else checked32 (x.tmod y)
    | _ => none
  else none

theorem quotient_eq (x y : Int) : Core.quotient x y = x.tdiv y := by
  unfold Core.quotient
  split
  · exact (Int.tdiv_eq_ediv_of_nonneg (by omega)).symm
  · rw [Int.zero_sub, Int.zero_sub, ← Int.tdiv_eq_ediv_of_nonneg (by omega), Int.neg_tdiv,
        Int.neg_neg]

theorem int32_eq (x : Int) (h : fits x) : int32 x = .bv true 32 x := by
  unfold fits at h
  unfold int32 bitvector
  change Runtime.Value.bv true 32 (if true && decide (2 * (x % 4294967296) ≥ 4294967296)
    then x % 4294967296 - 4294967296 else x % 4294967296) = _
  congr 1
  simp
  split <;> omega

theorem checked32_eq {x z : Int} (h : checked32 x = some z) : fits z ∧ x = z := by
  unfold checked32 at h
  split at h <;> simp_all

theorem cStep_eq {op : Op} {x y z : Int} (h : cStep op x y = some z) :
    fits x ∧ fits y ∧ fits z ∧
    Core.binary op (.int x) (.int y) = .ok (.int z) := by
  unfold cStep at h
  split at h
  · rename_i fitsXY
    refine ⟨fitsXY.1, fitsXY.2, ?_⟩
    cases op <;> simp only at h
    all_goals try contradiction
    all_goals try split at h <;> first | contradiction | skip
    all_goals
      obtain ⟨hz, hz'⟩ := checked32_eq h
      refine ⟨hz, ?_⟩
      simp_all [Core.binary, quotient_eq, Int.tmod_def]
  · contradiction

/-- Wherever the C operator is defined the executable interpreter gives
the same signed result and leaves the heap untouched. -/
theorem arithmetic_eq {op : Op} {x y z : Int} (h : cStep op x y = some z) (heap : Heap) :
    (arithmetic op (int32 x) (int32 y)).run heap = (.ok (int32 z), heap) := by
  obtain ⟨hx, hy, _, eq⟩ := cStep_eq h
  rw [int32_eq x hx, int32_eq y hy]
  change (arithmeticResult (.bv true 32 x) (Core.binary op (.int x) (.int y))).run heap = _
  rw [eq]
  rfl

end XLang.GenC
