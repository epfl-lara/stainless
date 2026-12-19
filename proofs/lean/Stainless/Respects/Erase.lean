/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Basic
import Stainless.Resolve

/-!
# The resolution and erasure of types that match

Two types that match resolve to types with the same erasure (`resolve_type_eq`), as the oracle
respects matching types. An erased type has no free variable: it matches itself in the
environment without type bindings (`closedN_erase`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-! ## Matching types resolve alike -/

section
variable {O : Oracle} (hV : RespectsValues O)
include hV

theorem resolve_type_eq {ta tb : List TypeBinding} {rho : List IdPair} {t u : Ty}
    {ps : List IdPair} (h : pair_type ta tb rho t u = some ps) :
    erase (O.resolve ta t) = erase (O.resolve tb u) := by
  obtain ⟨ps', h'⟩ := pair_type_nil h
  have := hV.resolve ta t tb u
  simp only [respects_resolve, h', decide_eq_true_eq] at this
  exact this

theorem resolve_all_eq' {ta tb : List TypeBinding} {rho : List IdPair} {ts us : List Ty}
    {ps : List IdPair} (h : pair_types ta tb rho ts us = some ps) :
    erase_all (O.resolve_all ta ts) = erase_all (O.resolve_all tb us) := by
  obtain ⟨ps', h'⟩ := pair_types_nil h
  have := hV.resolve_all ta ts tb us
  simp only [respects_resolve_all, h', decide_eq_true_eq] at this
  exact this

variable (hO : O.Sound)
include hO

theorem resolve_params_eq {ta tb : List TypeBinding} : ∀ {rho : List IdPair} {ps qs : List Param}
    {xs : List IdPair}, pair_params ta tb rho ps qs = some xs →
    erase_params (O.resolve_params ta ps) = erase_params (O.resolve_params tb qs)
  | _, [], [], _, _ => by rw [resolve_params_nil hO, resolve_params_nil hO]
  | _, [], _ :: _, _, h => by simp [pair_params] at h
  | _, .Param _ _ :: _, [], _, h => by simp [pair_params] at h
  | _, .Param x t :: ps, .Param y u :: qs, _, h => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    rw [resolve_params_cons hO, resolve_params_cons hO, erase_params, erase_params,
      resolve_type_eq hV h1, resolve_params_eq h2]

end

/-! ## Erased types read no variable -/

/-- A type that matches itself in any type environments and under any pairing, pairing no free
variable. -/
def Closed (t : Ty) : Prop := ∀ ta tb rho, pair_type ta tb rho t t = some []

theorem closed_list : ∀ (ts : List Ty), (∀ t ∈ ts, Closed t) →
    ∀ ta tb rho, pair_types ta tb rho ts ts = some []
  | [], _, _, _, _ => by simp [pair_types]
  | t :: ts, h, ta, tb, rho => by
    simp only [pair_types, h t List.mem_cons_self ta tb rho,
      closed_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) ta tb rho, join_some_some,
      List.append_nil]

theorem mem_erase_all : ∀ {ts : List Ty} {t : Ty}, t ∈ erase_all ts → ∃ a ∈ ts, t = erase a
  | [], _, h => by simp [erase_all] at h
  | a :: ts, t, h => by
    simp only [erase_all, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨a, List.mem_cons_self, rfl⟩
    · obtain ⟨b, hb, rfl⟩ := mem_erase_all h; exact ⟨b, List.mem_cons_of_mem _ hb, rfl⟩

theorem mem_erase_params' : ∀ {ps : List Param} {t : Ty}, t ∈ erase_params ps →
    ∃ x a, Param.Param x a ∈ ps ∧ t = erase a
  | [], _, h => by simp [erase_params] at h
  | .Param x a :: ps, t, h => by
    simp only [erase_params, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨x, a, List.mem_cons_self, rfl⟩
    · obtain ⟨y, b, hb, rfl⟩ := mem_erase_params' h
      exact ⟨y, b, List.mem_cons_of_mem _ hb, rfl⟩

theorem mem_append_types' : ∀ {xs ys : List Ty} {t : Ty}, t ∈ append_types xs ys → t ∈ xs ∨ t ∈ ys
  | [], ys, t, h => by simp only [append_types] at h; exact .inr h
  | a :: xs, ys, t, h => by
    simp only [append_types, List.mem_cons] at h
    rcases h with rfl | h
    · exact .inl List.mem_cons_self
    · rcases mem_append_types' h with h | h
      · exact .inl (List.mem_cons_of_mem _ h)
      · exact .inr h

theorem closed_shape {t : Ty} (ht : ∀ x, t ≠ .TypeParameter x)
    (h : ∀ ta tb rho, pair_shape ta tb rho t t = some []) : Closed t := fun ta tb rho => by
  rw [pair_type_shape ht (not_bound ht)]; exact h ta tb rho

/-- A type that matches itself without type bindings and under any pairing, pairing no free
variable. -/
def ClosedN (t : Ty) : Prop := ∀ rho, pair_type [] [] rho t t = some []

theorem closedN_list : ∀ (ts : List Ty), (∀ t ∈ ts, ClosedN t) →
    ∀ rho, pair_types [] [] rho ts ts = some []
  | [], _, _ => by simp [pair_types]
  | t :: ts, h, rho => by
    simp only [pair_types, h t List.mem_cons_self rho,
      closedN_list ts (fun a ha => h a (List.mem_cons_of_mem _ ha)) rho, join_some_some,
      List.append_nil]

theorem closedN_shape {t : Ty} (h : ∀ rho, pair_shape [] [] rho t t = some []) : ClosedN t :=
  fun rho => by
    rw [pair_type_unfold]
    have hb : bound [] t = false := by cases t <;> simp [bound, lookup_type]
    rw [ite_cond_eq_false _ _ (by simp [hb]), ite_cond_eq_false _ _ (by simp [hb])]
    exact h rho

/-- An erased type reads no variable. -/
theorem closedN_erase_k : ∀ s : Nat, ∀ t : Ty, sizeOf t < s → ClosedN (erase t) := by
  intro s
  induction s with
  | zero => intro t hs; omega
  | succ s ih =>
    intro t hs
    have hall : ∀ ts : List Ty, sizeOf ts < s + 1 → ∀ t ∈ erase_all ts, ClosedN t :=
      fun ts hts t ht => by
        obtain ⟨a, ha, rfl⟩ := mem_erase_all ht
        exact ih a (by have := List.sizeOf_lt_of_mem ha; omega)
    have hpar : ∀ ps : List Param, sizeOf ps < s + 1 → ∀ t ∈ erase_params ps, ClosedN t :=
      fun ps hps t ht => by
        obtain ⟨x, a, ha, rfl⟩ := mem_erase_params' ht
        exact ih a (by have := param_size ha; omega)
    cases t <;> (try simp at hs)
    case RefinementType x a p => simp only [erase]; exact ih a (by omega)
    all_goals simp only [erase]
    all_goals refine closedN_shape fun rho => ?_
    all_goals first
      | (simp [pair_shape, pairs_if]; done)
      | skip
    case TupleType ts => simp only [pair_shape]; exact closedN_list _ (hall ts (by omega)) rho
    case SetType a => simp only [pair_shape]; exact ih a (by omega) rho
    case BagType a => simp only [pair_shape]; exact ih a (by omega) rho
    case ArrayType a => simp only [pair_shape]; exact ih a (by omega) rho
    case MapType a b =>
      simp only [pair_shape, ih a (by omega) rho, ih b (by omega) rho,
        join_some_some, List.append_nil]
    case FunctionType ts a =>
      simp only [pair_shape, closedN_list _ (hall ts (by omega)) rho,
        ih a (by omega) rho, join_some_some, List.append_nil]
    case ADTType n ts =>
      simp only [pair_shape, closedN_list _ (hall ts (by omega)) rho, pairs_if, decide_true,
        dite_true, join_some_some, List.append_nil]
    case PiType ps a =>
      simp only [pair_shape, closedN_list _ (hpar ps (by omega)) rho,
        ih a (by omega) rho, join_some_some, List.append_nil]
    case SigmaType ps a =>
      simp only [pair_shape]
      refine closedN_list _ (fun t ht => ?_) rho
      rcases mem_append_types' ht with h | h
      · exact hpar ps (by omega) t h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        subst h; exact ih a (by omega)

theorem closedN_erase (t : Ty) : ClosedN (erase t) := closedN_erase_k _ t (Nat.lt_succ_self _)

theorem closedN_erase_all (ts : List Ty) (rho : List IdPair) :
    pair_types [] [] rho (erase_all ts) (erase_all ts) = some [] :=
  closedN_list _ (fun t ht => by obtain ⟨a, -, rfl⟩ := mem_erase_all ht; exact closedN_erase a) rho

theorem closedN_erase_params (ps : List Param) (rho : List IdPair) :
    pair_types [] [] rho (erase_params ps) (erase_params ps) = some [] :=
  closedN_list _ (fun t ht => by
    obtain ⟨_, a, -, rfl⟩ := mem_erase_params' ht; exact closedN_erase a) rho

theorem closedN_erase_sigma (ps : List Param) (a : Ty) (rho : List IdPair) :
    pair_types [] [] rho (append_types (erase_params ps) [erase a])
      (append_types (erase_params ps) [erase a]) = some [] := by
  refine closedN_list _ (fun t ht => ?_) rho
  rcases mem_append_types' ht with h | h
  · obtain ⟨_, b, -, rfl⟩ := mem_erase_params' h; exact closedN_erase b
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    subst h; exact closedN_erase a

theorem closedN_erase_fn (ps : List Param) (a : Ty) (rho : List IdPair) :
    pair_type [] [] rho (.FunctionType (erase_params ps) (erase a))
      (.FunctionType (erase_params ps) (erase a)) = some [] := by
  have := closedN_erase (.PiType ps a) rho
  simpa only [erase] using this

/-- A match without pairs holds in all environments. -/
theorem G.closed {v1 v2 : List Binding} {a : Option (List IdPair)} (h : a = Option.some []) :
    G [] v1 v2 a :=
  ⟨[], h, fun x y qs hq hm => by
    simp only [pair_var, Option.some.injEq] at hq
    subst hq
    exact absurd (hm _ List.mem_cons_self) (by simp)⟩

end Stainless.Equivalent
