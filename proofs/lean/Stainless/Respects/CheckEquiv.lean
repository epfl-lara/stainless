/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Erase
import Stainless.EquivTrans

/-!
# Equivalent values are admissible alike

Admissibility asks for an equivalent value that checks against the erased type under well-typed
instances and the program's lambdas (`admissible`). Because equivalence of values is symmetric and
transitive (`eqv_symm`, `eqv_trans`), equivalent values are admissible alike (`admissible_ev`), and
admissibility reads only the erasure of the type (`admissible_erase`).
-/

namespace Stainless.Equivalent

open Stainless.Semantics

/-- Admissibility reads only the erasure of the type. -/
theorem admissible_erase {O : Oracle} {P : Program} {L : List LambdaEntry} {t u : Ty} {v : Value}
    (h : erase t = erase u) : admissible O P L t v = admissible O P L u v := by
  unfold admissible; rw [h]

open Classical in
/-- Equivalent values are admissible alike: admissibility asks for an equivalent value that
checks, and equivalence is symmetric and transitive. -/
theorem admissible_ev {O : Oracle} (P : Program) (L : List LambdaEntry) (t : Ty) {v w : Value}
    (h : EV v w) : admissible O P L t v = admissible O P L t w := by
  have key : ∀ {a b : Value}, EV a b → admissible O P L t a = true → admissible O P L t b = true := by
    intro a b hab ha
    unfold admissible at ha ⊢
    obtain ⟨u, gt, hg⟩ := of_decide_eq_true ha
    simp only [Bool.and_eq_true] at hg
    exact decide_eq_true ⟨u, gt, by
      simp only [Bool.and_eq_true]; exact ⟨eqv_trans (eqv_symm hab) hg.1, hg.2⟩⟩
  cases ha : admissible O P L t v <;> cases hb : admissible O P L t w
  · rfl
  · rw [key (eqv_symm h) hb] at ha; cases ha
  · rw [key h ha] at hb; cases hb
  · rfl

end Stainless.Equivalent
