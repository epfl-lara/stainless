/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.Project
import GenC.Semantics

namespace GenC

/-- The observation includes the final store, even on an exceptional exit. -/
def observe (p : Program) (fuel : Nat) (fn : String) (args : List Value) (s : Store) :=
  (project p).map fun code => execute code fuel fn args s

theorem observe_roundtrip (p : Program) (fuel : Nat) (fn : String) (args : List Value) (s : Store) :
    (read (write p)).bind (fun q => observe q fuel fn args s) = observe p fuel fn args s := by
  rw [read_write]
  rfl

theorem store_eq (s : Store) (a : Nat) (v : Value) (h : a < s.memory.size) :
    (store a v).run s = (.ok (), {s with memory := s.memory.set a v}) := by
  simp [store, ExceptT.run, ExceptT.mk, h]

theorem store_load (s : Store) (a : Nat) (v : Value) (h : a < s.memory.size)
    (init : v ≠ .uninitialized) :
    (load a).run ((store a v).run s).2 =
      (.ok v, {s with memory := s.memory.set a v}) := by
  rw [store_eq s a v h]
  cases v <;> first | contradiction | simp [load, ExceptT.run, ExceptT.mk, h]

theorem store_other (s : Store) (a b : Nat) (v : Value) (ha : a < s.memory.size) (hne : a ≠ b) :
    ((store a v).run s).2.memory[b]? = s.memory[b]? := by
  rw [store_eq s a v ha]
  simp [hne]

/-- Every successful integer result of the GenC binary operator has the same
    signed value in the XLang interpreter, with no XLang heap changes. -/
theorem binary_agrees {op : XLang.Core.Op} {x y z : Int}
    (h : binary op x y = .ok (.int z)) (heap : XLang.Runtime.Heap) :
    (XLang.Runtime.arithmetic op (XLang.Runtime.int32 x) (XLang.Runtime.int32 y)).run heap =
      (.ok (XLang.Runtime.int32 z), heap) := by
  apply XLang.GenC.arithmetic_eq
  cases op <;> simp [binary] at h
  all_goals split at h <;> simp_all

end GenC
