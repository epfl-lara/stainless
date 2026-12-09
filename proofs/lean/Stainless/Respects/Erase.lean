/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Basic

/-!
# The erasure of types that match

Two types that match have the same erasure (`erase_eq`), and an erased type has no free
variable: it matches itself in all environments (`gt_erase`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The erasures of `t` and of a type that it matches are the same closed type. -/
def ErOK (t : Ty) : Prop :=
  ∀ rho u ps, pair_type rho t u = some ps →
    erase t = erase u ∧ pair_type [] (erase t) (erase t) = some []

theorem er_types : ∀ ts : List Ty, (∀ t ∈ ts, ErOK t) → ∀ rho us ps,
    pair_types rho ts us = some ps →
    erase_all ts = erase_all us ∧ pair_types [] (erase_all ts) (erase_all ts) = some []
  | [], _, _, [], _, _ => by simp [erase_all, pair_types]
  | [], _, _, _ :: _, _, h => by simp [pair_types] at h
  | _ :: _, _, _, [], _, h => by simp [pair_types] at h
  | t :: ts, ih, rho, u :: us, ps, h => by
    simp only [pair_types] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
    obtain ⟨e1, c1⟩ := ih t List.mem_cons_self rho u xs h1
    obtain ⟨e2, c2⟩ := er_types ts (fun a ha => ih a (List.mem_cons_of_mem _ ha)) rho us ys h2
    exact ⟨by simp only [erase_all, e1, e2], by simp [erase_all, pair_types, c1, c2]⟩

theorem er_params : ∀ ps : List Param, (∀ x t, Param.Param x t ∈ ps → ErOK t) → ∀ rho qs xs,
    pair_params rho ps qs = some xs →
    erase_params ps = erase_params qs ∧
      pair_types [] (erase_params ps) (erase_params ps) = some []
  | [], _, _, [], _, _ => by simp [erase_params, pair_types]
  | [], _, _, _ :: _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, _, _, [], _, h => by simp [pair_params] at h
  | .Param x t :: ps, ih, rho, .Param y u :: qs, xs, h => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    obtain ⟨e1, c1⟩ := ih x t List.mem_cons_self rho u as h1
    obtain ⟨e2, c2⟩ :=
      er_params ps (fun x t ha => ih x t (List.mem_cons_of_mem _ ha)) _ qs bs h2
    exact ⟨by simp only [erase_params, e1, e2], by simp [erase_params, pair_types, c1, c2]⟩

theorem closed_append : ∀ (ts us : List Ty), pair_types [] ts ts = some [] →
    pair_types [] us us = some [] →
    pair_types [] (append_types ts us) (append_types ts us) = some []
  | [], _, _, h => by simpa [append_types] using h
  | t :: ts, us, h1, h2 => by
    simp only [pair_types] at h1
    obtain ⟨xs, ys, e1, e2, e3⟩ := join_some h1
    have hx : xs = [] ∧ ys = [] := by simpa using e3.symm
    obtain ⟨rfl, rfl⟩ := hx
    simp [append_types, pair_types, e1, closed_append ts us e2 h2]

theorem er_all : ∀ (s : Nat) (t : Ty), sizeOf t < s → ErOK t := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs rho u ps h
    cases t <;> (try simp at hs)
    case TupleType ts =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i us
      obtain ⟨e, c⟩ := er_types ts
        (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)) rho us ps h
      exact ⟨by simp only [erase, e], by simp [erase, pair_type, c]⟩
    case SetType a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i b
      obtain ⟨e, c⟩ := ih a (by omega) rho b ps h
      exact ⟨by simp only [erase, e], by simp [erase, pair_type, c]⟩
    case BagType a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i b
      obtain ⟨e, c⟩ := ih a (by omega) rho b ps h
      exact ⟨by simp only [erase, e], by simp [erase, pair_type, c]⟩
    case ArrayType a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i b
      obtain ⟨e, c⟩ := ih a (by omega) rho b ps h
      exact ⟨by simp only [erase, e], by simp [erase, pair_type, c]⟩
    case MapType a a' =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i b b'
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨e1, c1⟩ := ih a (by omega) rho b xs h1
      obtain ⟨e2, c2⟩ := ih a' (by omega) rho b' ys h2
      exact ⟨by simp only [erase, e1, e2], by simp [erase, pair_type, c1, c2]⟩
    case FunctionType ts a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i us b
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨e1, c1⟩ := er_types ts
        (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)) rho us xs h1
      obtain ⟨e2, c2⟩ := ih a (by omega) rho b ys h2
      exact ⟨by simp only [erase, e1, e2], by simp [erase, pair_type, c1, c2]⟩
    case ADTType s1 ts =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i s2 us
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨hs1, -⟩ := pairs_if_some h1
      obtain ⟨as, bs, h3, h4, -⟩ := join_some h2
      obtain ⟨he, -⟩ := pairs_if_some h3
      simp only [decide_eq_true_eq] at hs1 he
      subst hs1; subst he
      obtain ⟨e, c⟩ := er_types ts
        (fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega)) rho ts bs h4
      exact ⟨rfl, by simp [erase, pair_type, c]⟩
    case RefinementType x a p =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i y b q
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨e, c⟩ := ih a (by omega) rho b xs h1
      exact ⟨by simp only [erase, e], by simpa [erase] using c⟩
    case PiType qs a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i rs b
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨e1, c1⟩ := er_params qs
        (fun x t ha => ih t (by have := param_size ha; omega)) rho rs xs h1
      obtain ⟨e2, c2⟩ := ih a (by omega) _ b ys h2
      exact ⟨by simp only [erase, e1, e2], by simp [erase, pair_type, c1, c2]⟩
    case SigmaType qs a =>
      unfold pair_type at h; split at h <;> try (cases h; done)
      rename_i rs b
      obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
      obtain ⟨e1, c1⟩ := er_params qs
        (fun x t ha => ih t (by have := param_size ha; omega)) rho rs xs h1
      obtain ⟨e2, c2⟩ := ih a (by omega) _ b ys h2
      refine ⟨by simp only [erase, e1, e2], ?_⟩
      simp only [erase, pair_type]
      exact closed_append _ _ c1 (by simp [pair_types, c2])
    all_goals
      unfold pair_type at h; split at h <;> try (cases h; done)
      first
        | exact ⟨rfl, by simp [erase, pair_type]⟩
        | (obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
           obtain ⟨e1, -⟩ := pairs_if_some h1
           obtain ⟨e2, -⟩ := pairs_if_some h2
           simp only [decide_eq_true_eq] at e1 e2
           subst e1; subst e2
           exact ⟨rfl, by simp [erase, pair_type]⟩)
        | (obtain ⟨e1, -⟩ := pairs_if_some h
           simp only [decide_eq_true_eq] at e1
           subst e1
           exact ⟨rfl, by simp [erase, pair_type]⟩)

theorem erase_eq {rho : List IdPair} {t u : Ty} {ps : List IdPair}
    (h : pair_type rho t u = some ps) : erase t = erase u :=
  (er_all _ t (Nat.lt_succ_self _) rho u ps h).1

theorem erase_closed {rho : List IdPair} {t u : Ty} {ps : List IdPair}
    (h : pair_type rho t u = some ps) : pair_type [] (erase t) (erase u) = some [] := by
  obtain ⟨e, c⟩ := er_all _ t (Nat.lt_succ_self _) rho u ps h
  rw [← e]; exact c

theorem erase_all_eq {rho : List IdPair} {ts us : List Ty} {ps : List IdPair}
    (h : pair_types rho ts us = some ps) : erase_all ts = erase_all us :=
  (er_types ts (fun t _ => er_all _ t (Nat.lt_succ_self _)) rho us ps h).1

theorem erase_all_closed {rho : List IdPair} {ts us : List Ty} {ps : List IdPair}
    (h : pair_types rho ts us = some ps) :
    pair_types [] (erase_all ts) (erase_all us) = some [] := by
  obtain ⟨e, c⟩ := er_types ts (fun t _ => er_all _ t (Nat.lt_succ_self _)) rho us ps h
  rw [← e]; exact c

theorem erase_params_eq {rho : List IdPair} {ps qs : List Param} {xs : List IdPair}
    (h : pair_params rho ps qs = some xs) : erase_params ps = erase_params qs :=
  (er_params ps (fun _ t _ => er_all _ t (Nat.lt_succ_self _)) rho qs xs h).1

theorem erase_params_closed {rho : List IdPair} {ps qs : List Param} {xs : List IdPair}
    (h : pair_params rho ps qs = some xs) :
    pair_types [] (erase_params ps) (erase_params qs) = some [] := by
  obtain ⟨e, c⟩ := er_params ps (fun _ t _ => er_all _ t (Nat.lt_succ_self _)) rho qs xs h
  rw [← e]; exact c

/-- A match without pairs holds in all environments. -/
theorem G.closed {v1 v2 : List Binding} {a : Option (List IdPair)} (h : a = some []) :
    G [] v1 v2 a :=
  ⟨[], h, fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    exact absurd (hm _ List.mem_cons_self) (by simp)⟩

end Stainless.Equivalent
