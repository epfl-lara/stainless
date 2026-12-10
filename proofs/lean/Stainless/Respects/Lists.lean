/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Basic

/-!
# Simulation: the typing of lists of values

The definitions of the typing of lists of values, of the entries of bags and maps, and of the
components of Sigma types simulate those of equivalent questions.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-! ## Ordered answers -/

theorem Imp.refl (d : Bool) (a : Bool) : Imp d a a := by cases d <;> simp [Imp]

theorem Imp.of_eq {d : Bool} {a b : Bool} (h : a = b) : Imp d a b := h ▸ Imp.refl d a

theorem Imp.and {d : Bool} {a a' b b' : Bool} (h1 : Imp d a a') (h2 : Imp d b b') :
    Imp d (a && b) (a' && b') := by
  cases d <;> simp only [Imp, ite_true, Bool.false_eq_true, ite_false, Bool.and_eq_true] at * <;>
    exact fun h => ⟨h1 h.1, h2 h.2⟩

theorem Imp.or {d : Bool} {a a' b b' : Bool} (h1 : Imp d a a') (h2 : Imp d b b') :
    Imp d (a || b) (a' || b') := by
  cases d <;> simp only [Imp, ite_true, Bool.false_eq_true, ite_false, Bool.or_eq_true] at * <;>
    exact fun h => h.elim (fun h => Or.inl (h1 h)) (fun h => Or.inr (h2 h))

theorem Imp.not {d : Bool} {a a' : Bool} (h : Imp (!d) a a') : Imp d (!a) (!a') := by
  cases d <;> cases a <;> cases a' <;> simp [Imp] at *

/-- Existential statements are ordered where each witness of one gives a witness of the
other. -/
theorem Imp.ex {α β : Type} {d : Bool} {f : α → Bool} {g : β → Bool}
    {_ : Decidable (∃ x, f x = true)} {_ : Decidable (∃ y, g y = true)}
    (h1 : ∀ x, ∃ y, Imp d (f x) (g y)) (h2 : ∀ y, ∃ x, Imp d (f x) (g y)) :
    Imp d (decide (∃ x, f x = true)) (decide (∃ y, g y = true)) := by
  cases d <;> simp only [Imp, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  · rintro ⟨y, hy⟩; obtain ⟨x, hx⟩ := h2 y; exact ⟨x, hx hy⟩
  · rintro ⟨x, hx⟩; obtain ⟨y, hy⟩ := h1 x; exact ⟨y, hy hx⟩

/-- Universal statements are ordered where each instance of one is above an instance of the
other. -/
theorem Imp.all {α β : Type} {d : Bool} {f : α → Bool} {g : β → Bool}
    {_ : Decidable (∀ x, f x = true)} {_ : Decidable (∀ y, g y = true)}
    (h1 : ∀ x, ∃ y, Imp d (f x) (g y)) (h2 : ∀ y, ∃ x, Imp d (f x) (g y)) :
    Imp d (decide (∀ x, f x = true)) (decide (∀ y, g y = true)) := by
  cases d <;> simp only [Imp, ite_true, Bool.false_eq_true, ite_false, decide_eq_true_eq] at *
  · intro h x; obtain ⟨y, hy⟩ := h1 x; exact hy (h y)
  · intro h y; obtain ⟨x, hx⟩ := h2 y; exact hx (h x)

section
variable {O : Oracle}

/-- The questions that a definition consults positively only. -/
abbrev pos : Question → Bool := fun _ => true

theorem Hpos {d : Bool} {qa qa' : Question → Bool}
    (H : ∀ r r', QE r r' → Imp (d == pos r) (qa r) (qa' r')) {r r' : Question} (h : QE r r') :
    Imp d (qa r) (qa' r') := by
  simpa using H r r' h

theorem sim_have_types {P : Program} {env : Env} {vs : List Value} {ts : List Ty} {q' : Question}
    (h : QE (.have_types P env vs ts) q') : Sim O pos (.have_types P env vs ts) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws us
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rho, hg⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;> cases ts <;> cases us <;>
    simp only [pair_types] at hg <;> (try exact (G.not_none hg).elim) <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  rw [G.join_iff] at hg
  exact Imp.and (Hpos H ⟨rfl, rfl, hv.1, rho, hg.1⟩) (Hpos H ⟨rfl, rfl, hv.2, rho, hg.2⟩)

theorem sim_params {P : Program} {env : Env} {vs : List Value} {ps : List Param} {q' : Question}
    (h : QE (.params_have_types P env vs ps) q') :
    Sim O pos (.params_have_types P env vs ps) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws qs
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rho, hg⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;> rcases ps with _ | ⟨⟨x, t⟩, ps⟩ <;>
    rcases qs with _ | ⟨⟨y, u⟩, qs⟩ <;>
    simp only [pair_params] at hg <;> (try exact (G.not_none hg).elim) <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  rw [G.join_iff] at hg
  exact Imp.and (Hpos H ⟨rfl, rfl, hv.1, rho, hg.1⟩)
    (Hpos H ⟨rfl, rfl, hv.2, _, hg.2.cons x y hv.1⟩)

theorem sim_all_have_type {P : Program} {env : Env} {vs : List Value} {t : Ty} {q' : Question}
    (h : QE (.all_have_type P env vs t) q') : Sim O pos (.all_have_type P env vs t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, hg⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨rfl, rfl, hv.1, hg⟩) (Hpos H ⟨rfl, rfl, hv.2, hg⟩)

theorem sim_bag {P : Program} {env : Env} {xs : List BagEntry} {t : Ty} {q' : Question}
    (h : QE (.bag_has_type P env xs t) q') : Sim O pos (.bag_has_type P env xs t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, hg⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨x, n⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y, m⟩, ys⟩ <;> simp [EB] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨rfl, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Imp.refl _ _) (Hpos H ⟨rfl, rfl, hx, hg⟩)) (Hpos H ⟨rfl, rfl, hr, hg⟩)

theorem sim_map {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty} {q' : Question}
    (h : QE (.map_has_type P env xs t u) q') : Sim O pos (.map_has_type P env xs t u) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys t' u'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, hg, hg'⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> simp [EM] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨hk, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Hpos H ⟨rfl, rfl, hk, hg⟩) (Hpos H ⟨rfl, rfl, hx, hg'⟩))
    (Hpos H ⟨rfl, rfl, hr, hg, hg'⟩)

theorem sim_sigma {P : Program} {env : Env} {vs : List Value} {ps : List Param} {to : Ty}
    {q' : Question} (h : QE (.sigma_has_type P env vs ps to) q') :
    Sim O pos (.sigma_has_type P env vs ps to) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws qs to'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rho, hg⟩ := h
  intro d qa qa' H
  rw [G.join_iff] at hg
  obtain ⟨hp, ht⟩ := hg
  rcases ps with _ | ⟨⟨x, t⟩, ps⟩ <;> rcases qs with _ | ⟨⟨y, u⟩, qs⟩ <;>
    simp only [pair_params] at hp <;> (try exact (G.not_none hp).elim)
  · simp only [bind_pairs_seq] at ht
    rcases vs with _ | ⟨v, _ | ⟨v', vs⟩⟩ <;> rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;>
      simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
    exact Hpos H ⟨rfl, rfl, hv, rho, ht⟩
  · rw [G.join_iff] at hp
    simp only [bind_pairs_seq] at ht
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      (try exact Imp.refl _ _)
    refine Imp.and (Hpos H ⟨rfl, rfl, hv.1, rho, hp.1⟩) (Hpos H ⟨rfl, rfl, hv.2, ?_⟩)
    exact ⟨_, G.join_iff.mpr ⟨hp.2.cons x y hv.1, ht.cons x y hv.1⟩⟩

end

end Stainless.Equivalent
