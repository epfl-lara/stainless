/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Lists

/-!
# Simulation: the truth of predicates and propositions

The definitions of `holds`, `fails`, `invariant-holds`, `prop-holds` and `prop-fails` simulate
those of equivalent questions. A quantifier consults the typing of its parameters negatively
where it holds, and a failed extensional equality consults `ext-equal` negatively.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

theorem Imp.fw {a b : Bool} (h : Imp true a b) : a = true → b = true := by simpa [Imp] using h
theorem Imp.bw {a b : Bool} (h : Imp false a b) : b = true → a = true := by simpa [Imp] using h

theorem Imp.dec {d : Bool} {p q : Prop} {_ : Decidable p} {_ : Decidable q}
    (h1 : d = true → p → q) (h2 : d = false → q → p) : Imp d (decide p) (decide q) := by
  cases d <;> simp only [Imp, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq]
  · exact h2 rfl
  · exact h1 rfl

theorem band_dec {p : Prop} {_ : Decidable p} {b : Bool} :
    (decide p && b) = true ↔ p ∧ b = true := by simp

theorem band_dec' {p q : Prop} {_ : Decidable p} {_ : Decidable q} {b : Bool} :
    ((decide p && decide q) && b) = true ↔ (p ∧ q) ∧ b = true := by simp

theorem RR.ok' {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β} {b : β}
    (h : RR R r s) (e : s = .Ok b) : ∃ a, r = .Ok a ∧ R a b := by
  subst e; cases r <;> simp only [RR] at h
  exact ⟨_, rfl, h⟩

section
variable {O : Oracle} {d : Bool} {qa qa' : Question → Bool} {pol : Question → Bool}

/-- The order of the answers to equivalent questions that `pol` makes positive. -/
theorem Hp (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r')) {r r' : Question}
    (hp : pol r = true) (h : QE r r') : Imp d (qa r) (qa' r') := by
  simpa [hp] using H r r' h

/-- The order of the answers to equivalent questions that `pol` makes negative. -/
theorem Hn (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r')) {r r' : Question}
    (hp : pol r = false) (h : QE r r') : Imp (!d) (qa r) (qa' r') := by
  have := H r r' h
  rw [hp] at this
  cases d <;> simpa using this

/-- The questions that the truth of a proposition consults positively. -/
def polH : Question → Bool
  | .params_have_types .. => false
  | _ => true

/-- The questions that the failure of a proposition consults positively. -/
def polF : Question → Bool
  | .ext_equal .. => false
  | _ => true

theorem ge_of_prop {t u : Expr} {ta tb : List TypeBinding} {vars vars2 : List Binding}
    {pairs : List IdPair} (h : pair_expr ta tb [] t u = some pairs)
    (hc : equiv_captures pairs vars vars2 = true) :
    GE ta tb vars vars2 t u := ⟨[], pairs, h, Rel.of_captures hc⟩

theorem vhw_imp {P : Program} (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hpol : ∀ P env t, pol (.prop_holds P env t) = true) {v w : Value} (h : EV v w) :
    Imp d (value_holds_with O qa P v) (value_holds_with O qa' P w) := by
  apply eqv_elim _ _ h
  case scalar =>
    intro v hs
    cases v <;> simp [scalar] at hs <;> simp only [value_holds_with] <;> exact Imp.refl _ _
  case prop =>
    intro t ta vars u tb vars2 pairs hp hc
    simp only [value_holds_with]
    exact Hp H (hpol _ _ _) ⟨rfl, ge_of_prop hp hc⟩
  all_goals intros; simp only [value_holds_with]; exact Imp.refl _ _

theorem vfw_imp {P : Program} (H : ∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r'))
    (hpol : ∀ P env t, pol (.prop_fails P env t) = true) {v w : Value} (h : EV v w) :
    Imp d (value_fails_with O qa P v) (value_fails_with O qa' P w) := by
  apply eqv_elim _ _ h
  case scalar =>
    intro v hs
    cases v <;> simp [scalar] at hs <;> simp only [value_fails_with] <;> exact Imp.refl _ _
  case prop =>
    intro t ta vars u tb vars2 pairs hp hc
    simp only [value_fails_with]
    exact Hp H (hpol _ _ _) ⟨rfl, ge_of_prop hp hc⟩
  all_goals intros; simp only [value_fails_with]; exact Imp.refl _ _

theorem sim_holds (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr} {q' : Question}
    (h : QE (.holds P env e) q') : Sim O pos (.holds P env e) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rho, hg⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith]
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, v, hh⟩
    obtain ⟨hv, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := eval_fw hV HG.fw fuel tys tys' hg hv
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vhw_imp H (fun _ _ _ => rfl) hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨v, hv, hvw⟩ := eval_bw hV HG.bw fuel tys tys' hg hw
    exact ⟨fuel, v, band_dec.mpr ⟨hv, (vhw_imp H (fun _ _ _ => rfl) hvw).bw hh⟩⟩

theorem sim_fails (hV : RespectsValues O) {P : Program} {env : Env} {e : Expr} {q' : Question}
    (h : QE (.fails P env e) q') : Sim O pos (.fails P env e) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' f
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rho, hg⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith]
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, v, hh⟩
    obtain ⟨hv, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := eval_fw hV HG.fw fuel tys tys' hg hv
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vfw_imp H (fun _ _ _ => rfl) hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨v, hv, hvw⟩ := eval_bw hV HG.bw fuel tys tys' hg hw
    exact ⟨fuel, v, band_dec.mpr ⟨hv, (vfw_imp H (fun _ _ _ => rfl) hvw).bw hh⟩⟩

theorem sim_invariant (hV : RespectsValues O) {P : Program} {f : Id} {args : List Ty}
    {tenv : List TypeBinding} {v : Value} {q' : Question}
    (h : QE (.invariant_holds P f args tenv v) q') :
    Sim O pos (.invariant_holds P f args tenv v) q' := by
  cases q' <;> try exact h.elim
  obtain ⟨rfl, rfl, ⟨ps, hps⟩, hv⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith]
  rename_i w0
  have hvs : EVs [v] [w0] := by simpa [EVs] using hv
  refine Imp.dec ?_ ?_
  · rintro rfl ⟨fuel, r, hh⟩
    obtain ⟨hr, hh⟩ := band_dec.mp hh
    obtain ⟨w, hw, hvw⟩ := call_fw hV HG.fw fuel f hps hvs hr
    exact ⟨fuel, w, band_dec.mpr ⟨hw, (vhw_imp H (fun _ _ _ => rfl) hvw).fw hh⟩⟩
  · rintro rfl ⟨fuel, w, hh⟩
    obtain ⟨hw, hh⟩ := band_dec.mp hh
    obtain ⟨r, hr, hvw⟩ := call_bw hV HG.bw fuel f hps hvs hw
    exact ⟨fuel, r, band_dec.mpr ⟨hr, (vhw_imp H (fun _ _ _ => rfl) hvw).bw hh⟩⟩

end

end Stainless.Equivalent
