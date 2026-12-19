/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Erase
import Stainless.Canon
import Stainless.Guarded

/-!
# Equivalent values check alike

Types that match erase alike (`ep_type`), and the type check of closures respects the match of
their lambdas: an expression that matches another, in contexts that give the variables that the
match pairs the same types, has its type (`type_of_pair`), so that equivalent values have one type
as far as the check goes, and check alike at every type (`checks_ev`), as do the closures that
values of function types are (`admissible_ev`).
-/

namespace Stainless.Equivalent

open Stainless.Semantics

variable {O : Oracle}

/-! ## Matching types erase alike once substituted -/

/-- The substitution of the check gives type parameters the types that `resolve` gives them. -/
theorem ctx_type_env_subst' : ∀ (tys : List TypeBinding) (x : Id),
    ctx_type (env_subst O tys) x =
      (lookup_type tys x).map (fun b => match b with | .TypeBinding _ u uenv => O.resolve uenv u)
  | [], _ => rfl
  | .TypeBinding y u uenv :: tys, x => by
    by_cases h : x = y
    · subst h; simp [env_subst, ctx_type, lookup_type]
    · simp [env_subst, ctx_type, lookup_type, h, ctx_type_env_subst' tys x]

theorem erase_all_append' : ∀ (ts us : List Ty),
    erase_all (append_types ts us) = append_types (erase_all ts) (erase_all us)
  | [], _ => by simp [append_types, erase_all]
  | t :: ts, us => by simp [append_types, erase_all, erase_all_append' ts us]

section
variable (hO : O.Sound) (tys : List TypeBinding)
include hO

mutual
/-- The substitution of the check erases to what `resolve` does. -/
theorem erase_subst_resolve : ∀ t : Ty,
    erase (subst_type (env_subst O tys) t) = erase (O.resolve tys t)
  | .TypeParameter x => by
    simp only [subst_type, ctx_type_env_subst', resolve_param hO]
    cases lookup_type tys x with
    | none => rfl
    | some b => obtain ⟨_, u, uenv⟩ := b; rfl
  | .TupleType ts => by
    simp only [resolve_tuple hO, subst_type, erase, erase_subst_resolve_all ts]
  | .SetType u => by simp only [resolve_set hO, subst_type, erase, erase_subst_resolve u]
  | .BagType u => by simp only [resolve_bag hO, subst_type, erase, erase_subst_resolve u]
  | .ArrayType u => by simp only [resolve_array hO, subst_type, erase, erase_subst_resolve u]
  | .MapType u w => by
    simp only [resolve_map hO, subst_type, erase, erase_subst_resolve u, erase_subst_resolve w]
  | .FunctionType ts u => by
    simp only [resolve_function hO, subst_type, erase, erase_subst_resolve_all ts,
      erase_subst_resolve u]
  | .ADTType _ ts => by
    simp only [resolve_adt hO, subst_type, erase, erase_subst_resolve_all ts]
  | .RefinementType _ u _ => by
    simp only [resolve_refinement hO, subst_type, erase]; exact erase_subst_resolve u
  | .PiType ps u => by
    simp only [resolve_pi hO, subst_type, erase, erase_subst_resolve_params ps,
      erase_subst_resolve u]
  | .SigmaType ps u => by
    simp only [resolve_sigma hO, subst_type, erase, erase_all_append',
      erase_subst_resolve_params ps, erase_all, erase_subst_resolve u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]; rfl
theorem erase_subst_resolve_all : ∀ ts : List Ty,
    erase_all (subst_types (env_subst O tys) ts) = erase_all (O.resolve_all tys ts)
  | [] => by rw [resolve_nil hO]; rfl
  | t :: ts => by
    rw [resolve_cons hO]
    simp only [subst_types, erase_all, erase_subst_resolve t, erase_subst_resolve_all ts]
theorem erase_subst_resolve_params : ∀ ps : List Param,
    erase_all (subst_params (env_subst O tys) ps) = erase_params (O.resolve_params tys ps)
  | [] => by rw [resolve_params_nil hO]; rfl
  | .Param _ t :: ps => by
    rw [resolve_params_cons hO]
    simp only [subst_params, erase_all, erase_params, erase_subst_resolve t,
      erase_subst_resolve_params ps]
end
end

section
variable (hV : RespectsValues O) (hO : O.Sound)
include hV hO

/-- Types that match, each in its own type environment, have one erased type once substituted. -/
theorem subst_pair {ta tb : List TypeBinding} {rho ps : List IdPair} {t u : Ty}
    (h : pair_type ta tb rho t u = some ps) :
    erase (subst_type (env_subst O ta) t) = erase (subst_type (env_subst O tb) u) := by
  rw [erase_subst_resolve hO, erase_subst_resolve hO]
  exact resolve_type_eq hV h

end

/-- What the type check asks of its two substitutions: matching types erase alike. -/
def SubPair (ta tb : List TypeBinding) (s1 s2 : List Param) : Prop :=
  ∀ rho t u ps, pair_type ta tb rho t u = some ps → erase (subst_type s1 t) = erase (subst_type s2 u)

theorem SubPair.types {ta tb : List TypeBinding} {s1 s2 : List Param} (H : SubPair ta tb s1 s2) :
    ∀ (ts us : List Ty) (rho ps : List IdPair), pair_types ta tb rho ts us = some ps →
      erase_all (subst_types s1 ts) = erase_all (subst_types s2 us)
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [pair_types] at h
  | _ :: _, [], _, _, h => by simp [pair_types] at h
  | t :: ts, u :: us, rho, ps, h => by
    simp only [pair_types] at h
    obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
    simp only [subst_types, erase_all, H rho t u xs h1, SubPair.types H ts us rho ys h2]

theorem SubPair.params {ta tb : List TypeBinding} {s1 s2 : List Param} (H : SubPair ta tb s1 s2) :
    ∀ (ps qs : List Param) (rho xs : List IdPair), pair_params ta tb rho ps qs = some xs →
      erase_all (subst_types s1 (param_types ps)) = erase_all (subst_types s2 (param_types qs))
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, h => by simp [pair_params] at h
  | .Param x t :: ps, .Param y u :: qs, rho, xs, h => by
    simp only [pair_params] at h
    obtain ⟨as, bs, h1, h2, -⟩ := join_some h
    simp only [param_types, subst_types, erase_all, H rho t u as h1,
      SubPair.params H ps qs _ bs h2]

theorem subPair_env (hV : RespectsValues O) (hO : O.Sound) (ta tb : List TypeBinding) :
    SubPair ta tb (env_subst O ta) (env_subst O tb) :=
  fun _ _ _ _ h => subst_pair hV hO h

/-! ## The substitution of the check reads only the erasure of a type -/

theorem subst_types_append (s : List Param) : ∀ ts us : List Ty,
    subst_types s (append_types ts us) = append_types (subst_types s ts) (subst_types s us)
  | [], _ => by simp [append_types, subst_types]
  | t :: ts, us => by simp [append_types, subst_types, subst_types_append s ts us]

mutual
theorem subst_erase (s : List Param) : ∀ t : Ty, subst_type s (erase t) = subst_type s t
  | .TupleType ts => by simp only [erase, subst_type, subst_erase_all s ts]
  | .SetType u => by simp only [erase, subst_type, subst_erase s u]
  | .BagType u => by simp only [erase, subst_type, subst_erase s u]
  | .ArrayType u => by simp only [erase, subst_type, subst_erase s u]
  | .MapType u w => by simp only [erase, subst_type, subst_erase s u, subst_erase s w]
  | .FunctionType ts u => by simp only [erase, subst_type, subst_erase_all s ts, subst_erase s u]
  | .ADTType _ ts => by simp only [erase, subst_type, subst_erase_all s ts]
  | .RefinementType _ u _ => by simp only [erase, subst_type]; exact subst_erase s u
  | .PiType ps u => by simp only [erase, subst_type, subst_erase_params s ps, subst_erase s u]
  | .SigmaType ps u => by
    simp only [erase, subst_type, subst_types_append, subst_erase_params s ps, subst_types,
      subst_erase s u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .PropType => by
    simp only [erase]
theorem subst_erase_all (s : List Param) : ∀ ts : List Ty,
    subst_types s (erase_all ts) = subst_types s ts
  | [] => by simp [erase_all, subst_types]
  | t :: ts => by simp only [erase_all, subst_types, subst_erase s t, subst_erase_all s ts]
theorem subst_erase_params (s : List Param) : ∀ ps : List Param,
    subst_types s (erase_params ps) = subst_params s ps
  | [] => by simp [erase_params, subst_types, subst_params]
  | .Param _ t :: ps => by
    simp only [erase_params, subst_types, subst_params, subst_erase s t, subst_erase_params s ps]
end

theorem erase_params_eq_all : ∀ ps : List Param, erase_params ps = erase_all (param_types ps)
  | [] => by simp [erase_params, erase_all, param_types]
  | .Param _ t :: ps => by simp [erase_params, erase_all, param_types, erase_params_eq_all ps]

/-- Parameters that erase alike have one type in the check. -/
theorem subst_params_eq (s : List Param) {ps qs : List Param} (h : erase_params ps = erase_params qs) :
    subst_types s (param_types ps) = subst_types s (param_types qs) := by
  rw [← subst_erase_all s (param_types ps), ← subst_erase_all s (param_types qs),
    ← erase_params_eq_all, ← erase_params_eq_all, h]

/-! ## Contexts related by a match -/

/-- The contexts give the same types to the variables that `rho` pairs, and to those it leaves
free that are among `ps`. -/
def CRel (rho ps : List IdPair) (c1 c2 : List Param) : Prop :=
  ∀ x y qs, pair_var rho x y = some qs → (∀ q ∈ qs, q ∈ ps) → ctx_type c1 x = ctx_type c2 y

theorem CRel.mono {rho ps ps' : List IdPair} {c1 c2 : List Param} (h : CRel rho ps c1 c2)
    (hs : ∀ q ∈ ps', q ∈ ps) : CRel rho ps' c1 c2 :=
  fun x y qs hq hm => h x y qs hq fun q hq => hs q (hm q hq)

theorem CRel.cons {rho ps : List IdPair} {c1 c2 : List Param} (h : CRel rho ps c1 c2)
    (x y : Id) (t : Ty) : CRel (.IdPair x y :: rho) ps (.Param x t :: c1) (.Param y t :: c2) := by
  intro x' y' qs hq hm
  simp only [pair_var] at hq
  simp only [ctx_type]
  split at hq
  · rename_i hx
    obtain ⟨hy, -⟩ := pairs_if_some hq
    simp only [decide_eq_true_eq] at hy
    subst hx; subst hy
    simp
  · rename_i hx
    split at hq
    · cases hq
    · rename_i hy
      rw [dite_eq_right_iff.2 (fun h' => absurd h' hx), dite_eq_right_iff.2 (fun h' => absurd h' hy)]
      exact h x' y' qs hq hm

theorem CRel.binds {ps0 : List IdPair} : ∀ (ps qs : List Param) (ts : List Ty) {rho : List IdPair}
    {c1 c2 : List Param}, ps.length = qs.length → ts.length = ps.length → CRel rho ps0 c1 c2 →
    CRel (bind_pairs ps qs rho) ps0 (append_params (zip_params (param_ids ps) ts) c1)
      (append_params (zip_params (param_ids qs) ts) c2)
  | [], [], [], _, _, _, _, _, h => by simpa [bind_pairs, param_ids, zip_params, append_params] using h
  | .Param x _ :: ps, .Param y _ :: qs, t :: ts, _, _, _, hl, ht, h => by
    simp only [bind_pairs, param_ids, zip_params, append_params]
    exact CRel.cons (CRel.binds ps qs ts (by simpa using hl) (by simpa using ht) h) x y t
  | [], _ :: _, _, _, _, _, hl, _, _ | _ :: _, [], _, _, _, _, hl, _, _ => by simp at hl
  | [], [], _ :: _, _, _, _, _, ht, _ | _ :: _, _ :: _, [], _, _, _, _, ht, _ => by simp at ht

theorem subst_types_length (s : List Param) : ∀ ts : List Ty, (subst_types s ts).length = ts.length
  | [] => by simp [subst_types]
  | _ :: ts => by simp [subst_types, subst_types_length s ts]

theorem param_types_length : ∀ ps : List Param, (param_types ps).length = ps.length
  | [] => by simp [param_types]
  | .Param _ _ :: ps => by simp [param_types, param_types_length ps]

/-! ## The free variables of matching terms are paired -/

/-- Each variable of `pe` is paired under `pre` with one of `pf`, by pairs among those of the
match `m`, and back. -/
def Cv (pre : List IdPair) (m : Option (List IdPair)) (pe pf : Id → Prop) : Prop :=
  ∀ xs, m = some xs →
    (∀ z, pe z → ∃ w qs, pair_var pre z w = some qs ∧ (∀ q ∈ qs, q ∈ xs) ∧ pf w) ∧
    (∀ w, pf w → ∃ z qs, pair_var pre z w = some qs ∧ (∀ q ∈ qs, q ∈ xs) ∧ pe z)

section Cv
variable {pre : List IdPair} {pe pf : Id → Prop}

theorem Cv.none : Cv pre none pe pf := by intro xs h; cases h

theorem Cv.nil : Cv pre (some []) (fun _ => False) (fun _ => False) :=
  fun _ _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩

theorem Cv.pairs_if (c : Bool) : Cv pre (pairs_if c) (fun _ => False) (fun _ => False) :=
  fun _ _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩

theorem Cv.var (x y : Id) : Cv pre (pair_var pre x y) (fun z => z = x) (fun w => w = y) := by
  intro xs h
  exact ⟨fun z hz => ⟨y, xs, hz ▸ h, fun q hq => hq, rfl⟩,
    fun w hw => ⟨x, xs, hw ▸ h, fun q hq => hq, rfl⟩⟩

theorem Cv.iff {m : Option (List IdPair)} {pe' pf' : Id → Prop} (h : Cv pre m pe pf)
    (he : ∀ z, pe' z ↔ pe z) (hf : ∀ w, pf' w ↔ pf w) : Cv pre m pe' pf' := by
  intro xs hx
  obtain ⟨h1, h2⟩ := h xs hx
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨w, qs, a, b, c⟩ := h1 z ((he z).1 hz); exact ⟨w, qs, a, b, (hf w).2 c⟩
  · obtain ⟨z, qs, a, b, c⟩ := h2 w ((hf w).1 hw); exact ⟨z, qs, a, b, (he z).2 c⟩

theorem Cv.join {a b : Option (List IdPair)} {pa pb fa fb : Id → Prop} (ha : Cv pre a pa fa)
    (hb : Cv pre b pb fb) :
    Cv pre (join_pairs a b) (fun z => pa z ∨ pb z) (fun w => fa w ∨ fb w) := by
  intro ps h
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  obtain ⟨a1, a2⟩ := ha xs rfl
  obtain ⟨b1, b2⟩ := hb ys rfl
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · rcases hz with hz | hz
    · obtain ⟨w, qs, p, q, r⟩ := a1 z hz
      exact ⟨w, qs, p, fun t ht => List.mem_append_left _ (q t ht), .inl r⟩
    · obtain ⟨w, qs, p, q, r⟩ := b1 z hz
      exact ⟨w, qs, p, fun t ht => List.mem_append_right _ (q t ht), .inr r⟩
  · rcases hw with hw | hw
    · obtain ⟨z, qs, p, q, r⟩ := a2 w hw
      exact ⟨z, qs, p, fun t ht => List.mem_append_left _ (q t ht), .inl r⟩
    · obtain ⟨z, qs, p, q, r⟩ := b2 w hw
      exact ⟨z, qs, p, fun t ht => List.mem_append_right _ (q t ht), .inr r⟩

/-- Out of one binder. -/
theorem Cv.bind {m : Option (List IdPair)} {a b : Id} (h : Cv (.IdPair a b :: pre) m pe pf) :
    Cv pre m (fun z => z ≠ a ∧ pe z) (fun w => w ≠ b ∧ pf w) := by
  intro xs hx
  obtain ⟨h1, h2⟩ := h xs hx
  refine ⟨fun z ⟨hza, hz⟩ => ?_, fun w ⟨hwb, hw⟩ => ?_⟩
  · obtain ⟨w, qs, p, q, r⟩ := h1 z hz
    simp only [pair_var, hza, dite_false] at p
    by_cases hwb : w = b
    · simp [hwb] at p
    · simp only [hwb, dite_false] at p; exact ⟨w, qs, p, q, hwb, r⟩
  · obtain ⟨z, qs, p, q, r⟩ := h2 w hw
    simp only [pair_var] at p
    by_cases hza : z = a
    · simp only [hza, dite_true] at p
      obtain ⟨hc, -⟩ := pairs_if_some p
      simp at hc; exact absurd hc hwb
    · simp only [hza, hwb, dite_false] at p; exact ⟨z, qs, p, q, hza, r⟩

/-- Out of the binders of parameters, all at once. -/
theorem Cv.binds {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Cv (bind_pairs ps qs pre) m pe pf →
      Cv pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.iff (fun x => by simp [param_ids, mem_id])
      (fun y => by simp [param_ids, mem_id])
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs] at h
    refine (Cv.binds ps qs (by simpa using hl) h.bind).iff ?_ ?_
    · intro x; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all
    · intro y; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all

/-- Out of the binders of parameters, one after the other. -/
theorem Cv.binds_seq {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Cv (bind_pairs_seq ps qs pre) m pe pf →
      Cv pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.iff (fun x => by simp [param_ids, mem_id])
      (fun y => by simp [param_ids, mem_id])
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs_seq] at h
    refine (Cv.binds_seq ps qs (by simpa using hl) h).bind.iff ?_ ?_
    · intro x; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all
    · intro y; simp only [param_ids, mem_id, Bool.or_eq_false_iff, decide_eq_false_iff_not]
      constructor <;> intro h <;> simp_all

/-- A match of parameters, then of what they bind. -/
theorem Cv.join_params {tys1 tys2 : List TypeBinding} {ps qs : List Param}
    {m : Option (List IdPair)} {pa pb fa fb : Id → Prop}
    (ha : Cv pre (pair_params tys1 tys2 pre ps qs) pa fa) (hb : ps.length = qs.length → Cv pre m pb fb) :
    Cv pre (join_pairs (pair_params tys1 tys2 pre ps qs) m) (fun z => pa z ∨ pb z) (fun w => fa w ∨ fb w) := by
  intro zs h
  obtain ⟨xs, ys, h1, _, _⟩ := join_some h
  exact Cv.join ha (hb (pair_params_length h1)) zs h

end Cv

section
variable {tys1 tys2 : List TypeBinding}

theorem cv_exprs : ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Cv pre (pair_expr tys1 tys2 pre e f) (fun x => occurs_free x e = true)
      (fun y => occurs_free y f = true)) →
    Cv pre (pair_exprs tys1 tys2 pre es fs) (fun x => occurs_free_exprs x es = true)
      (fun y => occurs_free_exprs y fs = true)
  | [], [], _, _ => by
    simp only [pair_exprs]; exact Cv.nil.iff (by simp [occurs_free_exprs]) (by simp [occurs_free_exprs])
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Cv.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Cv.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    exact (Cv.join (h e List.mem_cons_self pre f)
      (cv_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_exprs]) (by simp [occurs_free_exprs])

theorem cv_entries : ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Cv pre (pair_expr tys1 tys2 pre a f) (fun x => occurs_free x a = true)
        (fun y => occurs_free y f = true)) ∧
      (∀ pre f, Cv pre (pair_expr tys1 tys2 pre b f) (fun x => occurs_free x b = true)
        (fun y => occurs_free y f = true))) →
    Cv pre (pair_entries tys1 tys2 pre es fs) (fun x => occurs_free_entries x es = true)
      (fun y => occurs_free_entries y fs = true)
  | [], [], _, _ => by
    simp only [pair_entries]
    exact Cv.nil.iff (by simp [occurs_free_entries]) (by simp [occurs_free_entries])
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Cv.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Cv.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact (Cv.join (Cv.join (h1.1 pre c) (h1.2 pre d))
      (cv_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_entries, or_assoc]) (by simp [occurs_free_entries, or_assoc])

theorem cv_types : ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Cv pre (pair_type tys1 tys2 pre t u) (fun x => occurs_free_type x t = true)
      (fun y => occurs_free_type y u = true)) →
    Cv pre (pair_types tys1 tys2 pre ts us) (fun x => occurs_free_types x ts = true)
      (fun y => occurs_free_types y us = true)
  | [], [], _, _ => by
    simp only [pair_types]; exact Cv.nil.iff (by simp [occurs_free_types]) (by simp [occurs_free_types])
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Cv.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Cv.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    exact (Cv.join (h t List.mem_cons_self pre u)
      (cv_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_types]) (by simp [occurs_free_types])

theorem cv_params : ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ pre u, Cv pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) →
    Cv pre (pair_params tys1 tys2 pre ps qs) (fun x => occurs_free_params x ps = true)
      (fun y => occurs_free_params y qs = true)
  | [], [], _, _ => by
    simp only [pair_params]
    exact Cv.nil.iff (by simp [occurs_free_params]) (by simp [occurs_free_params])
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Cv.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Cv.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    exact (Cv.join (h x t List.mem_cons_self pre u)
      (cv_params ps qs (.IdPair x y :: pre)
        (fun x t ha => h x t (List.mem_cons_of_mem _ ha))).bind).iff
      (by simp [occurs_free_params]) (by simp [occurs_free_params])

/-! ## The variables that patterns bind -/

theorem binder_ids_acc (b : Option Id) (acc : List Id) :
    binder_ids b acc = binder_ids b [] ++ acc := by
  cases b <;> simp [binder_ids]

mutual
theorem pattern_ids_acc : ∀ (p : Pattern) (acc : List Id),
    pattern_ids p acc = pattern_ids p [] ++ acc
  | .WildcardPattern b, acc => by simp only [pattern_ids]; exact binder_ids_acc b acc
  | .ADTPattern b _ subs, acc => by
    simp only [pattern_ids]
    rw [patterns_ids_acc subs acc, binder_ids_acc, binder_ids_acc b (patterns_ids subs [])]; simp
  | .TuplePattern b subs, acc => by
    simp only [pattern_ids]
    rw [patterns_ids_acc subs acc, binder_ids_acc, binder_ids_acc b (patterns_ids subs [])]; simp
  | .LiteralPattern b _, acc => by simp only [pattern_ids]; exact binder_ids_acc b acc
  | .AlternativePattern b _, acc => by simp only [pattern_ids]; exact binder_ids_acc b acc
  | .RefinementPattern under _ _, acc => by simp only [pattern_ids]; exact pattern_ids_acc under acc
  | .UnapplyPattern b _ _ _ _ _ _ _ subs, acc => by
    simp only [pattern_ids]
    rw [patterns_ids_acc subs acc, binder_ids_acc, binder_ids_acc b (patterns_ids subs [])]; simp
theorem patterns_ids_acc : ∀ (ps : List Pattern) (acc : List Id),
    patterns_ids ps acc = patterns_ids ps [] ++ acc
  | [], acc => by simp [patterns_ids]
  | p :: ps, acc => by
    simp only [patterns_ids]
    rw [patterns_ids_acc ps acc, pattern_ids_acc p, pattern_ids_acc p (patterns_ids ps [])]; simp
end

section
variable {tys1 tys2 : List TypeBinding}

/-- Out of the binder of a pattern. -/
theorem Cv.binder {b c : Option Id} (hs : same_binder b c = true) {pre : List IdPair}
    {m : Option (List IdPair)} {pe pf : Id → Prop} (h : Cv (pair_binder b c pre) m pe pf) :
    Cv pre m (fun x => x ∉ binder_ids b [] ∧ pe x) (fun y => y ∉ binder_ids c [] ∧ pf y) := by
  cases b <;> cases c <;> simp [same_binder] at hs <;> simp only [pair_binder] at h
  · exact h.iff (by simp [binder_ids]) (by simp [binder_ids])
  · exact h.bind.iff (by simp [binder_ids]) (by simp [binder_ids])

mutual
/-- Out of the variables that two matching patterns bind. -/
theorem Cv.pat : ∀ (p q : Pattern) {r ys pre : List IdPair} {m : Option (List IdPair)}
    {pe pf : Id → Prop}, pair_pattern tys1 tys2 r p q = some ys →
    Cv (binder_pairs p q pre) m pe pf →
    Cv pre m (fun x => x ∉ pattern_ids p [] ∧ pe x) (fun y => y ∉ pattern_ids q [] ∧ pf y)
  | .WildcardPattern b, .WildcardPattern c, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    simp only [binder_pairs] at h; simp only [pattern_ids]
    exact Cv.binder (pairs_if_some hpq).1 h
  | .ADTPattern b _ subs, .ADTPattern c _ subs2, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, h2, -⟩ := join_some hpq
    have hs := (pairs_if_some h1).1
    simp only [Bool.and_eq_true] at hs
    simp only [binder_pairs] at h; simp only [pattern_ids]
    refine (Cv.pats subs subs2 h2 (Cv.binder hs.1 h)).iff ?_ ?_ <;> intro z <;>
      rw [binder_ids_acc] <;> simp only [List.mem_append, not_or, and_assoc, and_comm, and_left_comm]
  | .TuplePattern b subs, .TuplePattern c subs2, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, h2, -⟩ := join_some hpq
    simp only [binder_pairs] at h; simp only [pattern_ids]
    refine (Cv.pats subs subs2 h2 (Cv.binder (pairs_if_some h1).1 h)).iff ?_ ?_ <;> intro z <;>
      rw [binder_ids_acc] <;> simp only [List.mem_append, not_or, and_assoc, and_comm, and_left_comm]
  | .LiteralPattern b _, .LiteralPattern c _, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, -, -⟩ := join_some hpq
    simp only [binder_pairs] at h; simp only [pattern_ids]
    exact Cv.binder (pairs_if_some h1).1 h
  | .AlternativePattern b _, .AlternativePattern c _, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, -, -⟩ := join_some hpq
    simp only [binder_pairs] at h; simp only [pattern_ids]
    exact Cv.binder (pairs_if_some h1).1 h
  | .RefinementPattern under _ _, .RefinementPattern under2 _ _, _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, -, -⟩ := join_some hpq
    simp only [binder_pairs] at h; simp only [pattern_ids]
    exact Cv.pat under under2 h1 h
  | .UnapplyPattern b _ _ _ _ _ _ _ subs, .UnapplyPattern c _ _ _ _ _ _ _ subs2,
      _, _, _, _, _, _, hpq, h => by
    unfold pair_pattern at hpq
    obtain ⟨_, _, h1, h2, -⟩ := join_some hpq
    obtain ⟨_, _, -, h3, -⟩ := join_some h2
    obtain ⟨_, _, -, h4, -⟩ := join_some h3
    obtain ⟨_, _, -, h5, -⟩ := join_some h4
    obtain ⟨_, _, -, h6, -⟩ := join_some h5
    have hs := (pairs_if_some h1).1
    simp only [Bool.and_eq_true] at hs
    simp only [binder_pairs] at h; simp only [pattern_ids]
    refine (Cv.pats subs subs2 h6 (Cv.binder hs.1 h)).iff ?_ ?_ <;> intro z <;>
      rw [binder_ids_acc] <;> simp only [List.mem_append, not_or, and_assoc, and_comm, and_left_comm]
  | .WildcardPattern _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .WildcardPattern _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .WildcardPattern _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .WildcardPattern _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .WildcardPattern _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .WildcardPattern _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .ADTPattern _ _ _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .TuplePattern _ _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .LiteralPattern _ _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .AlternativePattern _ _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .RefinementPattern _ _ _, .UnapplyPattern _ _ _ _ _ _ _ _ _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .WildcardPattern _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .ADTPattern _ _ _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .TuplePattern _ _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .LiteralPattern _ _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .AlternativePattern _ _, _, _, _, _, _, _, hpq, _
  | .UnapplyPattern _ _ _ _ _ _ _ _ _, .RefinementPattern _ _ _, _, _, _, _, _, _, hpq, _ => by
    unfold pair_pattern at hpq; cases hpq
theorem Cv.pats : ∀ (ps qs : List Pattern) {r ys pre : List IdPair} {m : Option (List IdPair)}
    {pe pf : Id → Prop}, pair_patterns tys1 tys2 r ps qs = some ys →
    Cv (binders_pairs ps qs pre) m pe pf →
    Cv pre m (fun x => x ∉ patterns_ids ps [] ∧ pe x) (fun y => y ∉ patterns_ids qs [] ∧ pf y)
  | [], [], _, _, _, _, _, _, _, h => by
    simp only [binders_pairs] at h
    exact h.iff (by simp [patterns_ids]) (by simp [patterns_ids])
  | [], _ :: _, _, _, _, _, _, _, hpq, _ => by unfold pair_patterns at hpq; cases hpq
  | _ :: _, [], _, _, _, _, _, _, hpq, _ => by unfold pair_patterns at hpq; cases hpq
  | p :: ps, q :: qs, _, _, _, _, _, _, hpq, h => by
    unfold pair_patterns at hpq
    obtain ⟨_, _, h1, h2, -⟩ := join_some hpq
    simp only [binders_pairs] at h
    refine (Cv.pats ps qs h2 (Cv.pat p q h1 h)).iff ?_ ?_ <;> intro z <;>
      simp only [patterns_ids] <;> rw [pattern_ids_acc] <;>
      simp only [List.mem_append, not_or, and_assoc, and_comm, and_left_comm]
end

/-- A match of patterns, then of what they bind. -/
theorem Cv.join_pat {pre : List IdPair} {p q : Pattern} {m : Option (List IdPair)}
    {pa pb fa fb : Id → Prop}
    (ha : Cv pre (pair_pattern tys1 tys2 pre p q) pa fa)
    (hb : ∀ ys, pair_pattern tys1 tys2 pre p q = some ys → Cv pre m pb fb) :
    Cv pre (join_pairs (pair_pattern tys1 tys2 pre p q) m) (fun z => pa z ∨ pb z)
      (fun w => fa w ∨ fb w) := by
  intro zs h
  obtain ⟨xs, ys, h1, _, _⟩ := join_some h
  exact Cv.join ha (hb xs h1) zs h

theorem cv_patterns : ∀ (ps qs : List Pattern) (pre : List IdPair),
    (∀ p ∈ ps, ∀ pre q, Cv pre (pair_pattern tys1 tys2 pre p q)
      (fun x => occurs_free_pattern x p = true) (fun y => occurs_free_pattern y q = true)) →
    Cv pre (pair_patterns tys1 tys2 pre ps qs) (fun x => occurs_free_patterns x ps = true)
      (fun y => occurs_free_patterns y qs = true)
  | [], [], _, _ => by
    unfold pair_patterns
    exact Cv.nil.iff (by simp [occurs_free_patterns]) (by simp [occurs_free_patterns])
  | [], _ :: _, _, _ => by unfold pair_patterns; exact Cv.none
  | _ :: _, [], _, _ => by unfold pair_patterns; exact Cv.none
  | p :: ps, q :: qs, pre, h => by
    unfold pair_patterns
    exact (Cv.join (h p List.mem_cons_self pre q)
      (cv_patterns ps qs pre fun a ha => h a (List.mem_cons_of_mem _ ha))).iff
      (by simp [occurs_free_patterns]) (by simp [occurs_free_patterns])

theorem cv_array_entries : ∀ (es fs : List ArrayEntry) (pre : List IdPair),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ pre f, Cv pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) →
    Cv pre (pair_array_entries tys1 tys2 pre es fs)
      (fun x => occurs_free_array_entries x es = true)
      (fun y => occurs_free_array_entries y fs = true)
  | [], [], _, _ => by
    unfold pair_array_entries
    exact Cv.nil.iff (by simp [occurs_free_array_entries]) (by simp [occurs_free_array_entries])
  | [], _ :: _, _, _ => by unfold pair_array_entries; exact Cv.none
  | .ArrayEntry _ _ :: _, [], _, _ => by unfold pair_array_entries; exact Cv.none
  | .ArrayEntry i e :: es, .ArrayEntry j g :: fs, pre, h => by
    unfold pair_array_entries
    exact (Cv.join (Cv.pairs_if _) (Cv.join (h i e List.mem_cons_self pre g)
      (cv_array_entries es fs pre fun i a ha => h i a (List.mem_cons_of_mem _ ha)))).iff
      (by simp [occurs_free_array_entries]) (by simp [occurs_free_array_entries])

theorem cv_guard (g h : Option Expr) (pre : List IdPair)
    (hg : ∀ e, g = some e → ∀ pre f, Cv pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) :
    Cv pre (pair_guard tys1 tys2 pre g h) (fun x => occurs_free_guard x g = true)
      (fun y => occurs_free_guard y h = true) := by
  cases g <;> cases h <;> unfold pair_guard
  · exact Cv.nil.iff (by simp [occurs_free_guard]) (by simp [occurs_free_guard])
  · exact Cv.none
  · exact Cv.none
  · exact (hg _ rfl _ _).iff (by simp [occurs_free_guard]) (by simp [occurs_free_guard])

theorem cv_cases : ∀ (cs ds : List MatchCase) (pre : List IdPair),
    (∀ p g r, MatchCase.MatchCase p g r ∈ cs →
      (∀ pre q, Cv pre (pair_pattern tys1 tys2 pre p q)
        (fun x => occurs_free_pattern x p = true) (fun y => occurs_free_pattern y q = true)) ∧
      (∀ e, g = some e → ∀ pre f, Cv pre (pair_expr tys1 tys2 pre e f)
        (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) ∧
      (∀ pre f, Cv pre (pair_expr tys1 tys2 pre r f)
        (fun x => occurs_free x r = true) (fun y => occurs_free y f = true))) →
    Cv pre (pair_cases tys1 tys2 pre cs ds) (fun x => occurs_free_cases x cs = true)
      (fun y => occurs_free_cases y ds = true)
  | [], [], _, _ => by
    unfold pair_cases
    exact Cv.nil.iff (by simp [occurs_free_cases]) (by simp [occurs_free_cases])
  | [], _ :: _, _, _ => by unfold pair_cases; exact Cv.none
  | .MatchCase _ _ _ :: _, [], _, _ => by unfold pair_cases; exact Cv.none
  | .MatchCase p g r :: cs, .MatchCase q g' r' :: ds, pre, h => by
    unfold pair_cases
    obtain ⟨hp, hg, hr⟩ := h p g r List.mem_cons_self
    refine (Cv.join_pat (hp pre q) fun ys hys =>
      Cv.join (Cv.pat p q hys (cv_guard g g' _ hg))
        (Cv.join (Cv.pat p q hys (hr _ r'))
          (cv_cases cs ds pre fun a b c ha => h a b c (List.mem_cons_of_mem _ ha)))).iff ?_ ?_ <;>
      intro z <;> simp only [occurs_free_cases, Bool.or_eq_true, Bool.and_eq_true,
        Bool.not_eq_true'] <;>
      simp only [← Bool.not_eq_true, Stainless.Canon.mem_id_iff, and_or_left, or_assoc]

end

set_option hygiene false in
/-- The structure of one step of `cv_all`: the subterms are smaller than `s`. -/
macro "cv_auto" : tactic => `(tactic| repeat' (first
  | exact Cv.none
  | exact Cv.nil
  | exact Cv.pairs_if _
  | exact Cv.var _ _
  | apply Cv.join_params
  | apply Cv.join
  | exact ih.1 _ (by omega) _ _
  | exact ih.2.1 _ (by omega) _ _
  | exact ih.2.2 _ (by omega) _ _
  | exact (ih.1 _ (by omega) _ _).bind
  | exact fun hl => Cv.binds _ _ hl (ih.1 _ (by omega) _ _)
  | exact fun hl => Cv.binds _ _ hl (ih.2.1 _ (by omega) _ _)
  | exact fun hl => Cv.binds_seq _ _ hl (ih.2.1 _ (by omega) _ _)
  | exact cv_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact cv_types _ _ _ fun a ha => ih.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact cv_params _ _ _ fun x t ha => ih.2.1 t (by have := param_size ha; omega)
  | exact cv_array_entries _ _ _ fun i a ha => ih.1 a (by have := entry_size ha; omega)
  | exact cv_patterns _ _ _ fun a ha => ih.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact cv_cases _ _ _ fun p g r ha =>
      ⟨ih.2.2 p (by have := case_size ha; omega),
       fun e he => ih.1 e (by have := case_size ha; have := guard_size he; omega),
       ih.1 r (by have := case_size ha; omega)⟩
  | exact cv_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size ha; omega), ih.1 b (by have := pair_size ha; omega)⟩))

/-- One step of `cv_all`: the match, then the free variables. -/
macro "cv_step" : tactic => `(tactic| first
  | exact Cv.none
  | (apply Cv.iff
     · cv_auto
     all_goals intro z
     all_goals simp [occurs_free, occurs_free_type, occurs_free_pattern, or_assoc, and_assoc,
       or_comm, or_left_comm]))

theorem Cv.false {pre : List IdPair} (m : Option (List IdPair)) :
    Cv pre m (fun _ => False) (fun _ => False) :=
  fun _ _ => ⟨fun _ h => h.elim, fun _ h => h.elim⟩

/-- A type that matches another without pairing a variable, from no pairs, has no free
variable. -/
theorem no_free_of_closed {m : Option (List IdPair)} {pe pf : Id → Prop} (h : Cv [] m pe pf)
    (hm : m = some []) : (∀ z, ¬ pe z) ∧ (∀ w, ¬ pf w) := by
  obtain ⟨h1, h2⟩ := h [] hm
  refine ⟨fun z hz => ?_, fun w hw => ?_⟩
  · obtain ⟨w, qs, hp, hq, -⟩ := h1 z hz
    simp only [pair_var, Option.some.injEq] at hp
    subst hp; exact absurd (hq _ List.mem_cons_self) (by simp)
  · obtain ⟨z, qs, hp, hq, -⟩ := h2 w hw
    simp only [pair_var, Option.some.injEq] at hp
    subst hp; exact absurd (hq _ List.mem_cons_self) (by simp)

theorem closed_pairs_cv {pre : List IdPair} {m : Option (List IdPair)} {pe pf : Id → Prop}
    (h : Cv [] m pe pf) (pe' pf' : Id → Prop) (he : ∀ z, pe' z → False) (hf : ∀ w, pf' w → pf w) :
    Cv pre (closed_pairs m) pe' pf' := by
  intro xs hx
  rcases m with _ | _ | ⟨q, l⟩
  · cases hx
  · obtain ⟨-, h2⟩ := no_free_of_closed h rfl
    exact ⟨fun z hz => (he z hz).elim, fun w hw => (h2 w (hf w hw)).elim⟩
  · cases hx

theorem closed_pairs_cv' {pre : List IdPair} {m : Option (List IdPair)} {pe pf : Id → Prop}
    (h : Cv [] m pe pf) (pe' pf' : Id → Prop) (he : ∀ z, pe' z → pe z) (hf : ∀ w, pf' w → False) :
    Cv pre (closed_pairs m) pe' pf' := by
  intro xs hx
  rcases m with _ | _ | ⟨q, l⟩
  · cases hx
  · obtain ⟨h1, -⟩ := no_free_of_closed h rfl
    exact ⟨fun z hz => (h1 z (he z hz)).elim, fun w hw => (hf w hw).elim⟩
  · cases hx

set_option maxHeartbeats 8000000 in
theorem cv_all_k : ∀ (n : Nat) (tys1 tys2 : List TypeBinding), sizeOf tys1 + sizeOf tys2 < n →
    ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ pre f, Cv pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ pre u, Cv pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) ∧
    (∀ p : Pattern, sizeOf p < s → ∀ pre q, Cv pre (pair_pattern tys1 tys2 pre p q)
      (fun x => occurs_free_pattern x p = true) (fun y => occurs_free_pattern y q = true))
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | n + 1, tys1, tys2, hn, s => by
    have ihO : ∀ a b, sizeOf a + sizeOf b < n → ∀ t u,
        Cv [] (pair_type a b [] t u) (fun x => occurs_free_type x t = true)
          (fun y => occurs_free_type y u = true) := fun a b h t u =>
      (cv_all_k n a b h (sizeOf t + 1)).2.1 t (Nat.lt_succ_self _) [] u
    induction s with
    | zero => exact ⟨fun e hs => by omega, fun t hs => by omega, fun p hs => by omega⟩
    | succ s ih =>
      refine ⟨?_, ?_, ?_⟩
      · intro e hs pre f
        cases e <;> (try simp at hs) <;> unfold pair_expr <;> split <;> cv_step
      · intro t hs pre u
        rw [pair_type_unfold]
        by_cases h1 : bound tys1 t = true
        · obtain ⟨x, rfl⟩ := bound_tp h1
          obtain ⟨a, t1, tenv, hl1⟩ := bound_iff.1 h1
          have s1 := Stainless.Equivalent.lookup_type_size hl1
          rw [if_pos h1]
          by_cases h2 : bound tys2 u = true
          · obtain ⟨y, rfl⟩ := bound_tp h2
            rw [if_pos h2]
            exact (Cv.false _).iff (by simp [occurs_free_type]) (by simp [occurs_free_type])
          · rw [if_neg h2, unfold_left_eq, hl1]
            exact closed_pairs_cv (ihO tenv tys2 (by omega) t1 u) _ _
              (by simp [occurs_free_type]) (fun w hw => hw)
        · rw [if_neg h1]
          by_cases h2 : bound tys2 u = true
          · obtain ⟨y, rfl⟩ := bound_tp h2
            obtain ⟨b, u1, uenv, hl2⟩ := bound_iff.1 h2
            have s2 := Stainless.Equivalent.lookup_type_size hl2
            rw [if_pos h2, unfold_right_eq, hl2]
            exact closed_pairs_cv' (ihO tys1 uenv (by omega) t u1) _ _
              (fun z hz => hz) (by simp [occurs_free_type])
          · rw [if_neg h2]
            cases t <;> (try simp at hs) <;> unfold pair_shape <;> split <;> cv_step
      · intro p hs pre q
        cases p <;> (try simp at hs) <;> unfold pair_pattern <;> split <;> cv_step

theorem cv_expr {rho ps : List IdPair} {e f : Expr} (h : pair_expr tys1 tys2 rho e f = some ps) :
    (∀ x, occurs_free x e = true → ∃ y qs, pair_var rho x y = some qs ∧ (∀ q ∈ qs, q ∈ ps) ∧
      occurs_free y f = true) ∧
    (∀ y, occurs_free y f = true → ∃ x qs, pair_var rho x y = some qs ∧ (∀ q ∈ qs, q ∈ ps) ∧
      occurs_free x e = true) :=
  (cv_all_k (sizeOf tys1 + sizeOf tys2 + 1) tys1 tys2 (Nat.lt_succ_self _) (sizeOf e + 1)).1 e
    (Nat.lt_succ_self _) rho f ps h

end

/-! ## The type check respects matches -/

theorem join_iff {a b : Option (List IdPair)} {ps : List IdPair} :
    join_pairs a b = some ps ↔ ∃ xs ys, a = some xs ∧ b = some ys ∧ ps = xs ++ ys :=
  ⟨join_some, by rintro ⟨xs, ys, rfl, rfl, rfl⟩; simp⟩

theorem pairs_if_iff {c : Bool} {ps : List IdPair} : pairs_if c = some ps ↔ c = true ∧ ps = [] :=
  ⟨pairs_if_some, by rintro ⟨rfl, rfl⟩; simp⟩

/-- What a context says of the free variables of an expression, it says of those of a matching
one, in a related context. -/
theorem vars_pair {tys1 tys2 : List TypeBinding} (F : Option Ty → Bool) {rho ps : List IdPair} {e f : Expr} {c1 c2 : List Param}
    (h : pair_expr tys1 tys2 rho e f = some ps) (hc : CRel rho ps c1 c2) :
    (∀ z, ((!(occurs_free z e)) || F (ctx_type c1 z)) = true) ↔
      (∀ z, ((!(occurs_free z f)) || F (ctx_type c2 z)) = true) := by
  obtain ⟨h1, h2⟩ := cv_expr h
  constructor
  · intro H w
    cases hw : occurs_free w f
    · rfl
    · obtain ⟨z, qs, hp, hq, hz⟩ := h2 w hw
      have := H z
      rw [hz, hc z w qs hp hq] at this
      simpa using this
  · intro H z
    cases hz : occurs_free z e
    · rfl
    · obtain ⟨w, qs, hp, hq, hw⟩ := h1 z hz
      have := H w
      rw [hw, ← hc z w qs hp hq] at this
      simpa using this

theorem ctx_vars_pair {tys1 tys2 : List TypeBinding} {rho ps : List IdPair} {e f : Expr} {c1 c2 : List Param}
    (h : pair_expr tys1 tys2 rho e f = some ps) (hc : CRel rho ps c1 c2) : ctx_vars c1 e = ctx_vars c2 f := by
  simp only [ctx_vars]
  exact decide_eq_decide.2 (vars_pair (fun o => is_some_type o) h hc)

theorem eq_vars_pair {tys1 tys2 : List TypeBinding} (cs : List Constructor) (ss : List ADTSort) {rho ps : List IdPair}
    {e f : Expr} {c1 c2 : List Param} (h : pair_expr tys1 tys2 rho e f = some ps) (hc : CRel rho ps c1 c2) :
    eq_vars cs ss c1 e = eq_vars cs ss c2 f := by
  simp only [eq_vars]
  exact decide_eq_decide.2 (vars_pair (fun o => match o with
    | some t => eq_type ss (eq_sorts cs ss) [] t
    | none => false) h hc)

theorem is_error_pair {tys1 tys2 : List TypeBinding} {rho ps : List IdPair} {e f : Expr} (h : pair_expr tys1 tys2 rho e f = some ps) :
    is_error e = is_error f := by
  cases e <;> unfold pair_expr at h <;> split at h <;> first | rfl | (simp at h; done) | (cases h; rfl)

theorem erase_all_length' : ∀ ts : List Ty, (erase_all ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp [erase_all, erase_all_length' ts]

section
variable (hO : O.Sound)
include hO

mutual
theorem resolve_nil_eq : ∀ t : Ty, O.resolve [] t = t
  | .TypeParameter x => by rw [resolve_param hO]; rfl
  | .TupleType ts => by rw [resolve_tuple hO, resolve_all_nil_eq ts]
  | .SetType u => by rw [resolve_set hO, resolve_nil_eq u]
  | .BagType u => by rw [resolve_bag hO, resolve_nil_eq u]
  | .ArrayType u => by rw [resolve_array hO, resolve_nil_eq u]
  | .MapType u w => by rw [resolve_map hO, resolve_nil_eq u, resolve_nil_eq w]
  | .FunctionType ts u => by rw [resolve_function hO, resolve_all_nil_eq ts, resolve_nil_eq u]
  | .ADTType _ ts => by rw [resolve_adt hO, resolve_all_nil_eq ts]
  | .RefinementType _ u _ => by rw [resolve_refinement hO, resolve_nil_eq u]
  | .PiType ps u => by rw [resolve_pi hO, resolve_params_nil_eq ps, resolve_nil_eq u]
  | .SigmaType ps u => by rw [resolve_sigma hO, resolve_params_nil_eq ps, resolve_nil_eq u]
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .PropType => by rw [hO.resolve]
theorem resolve_all_nil_eq : ∀ ts : List Ty, O.resolve_all [] ts = ts
  | [] => resolve_nil hO _
  | t :: ts => by rw [resolve_cons hO, resolve_nil_eq t, resolve_all_nil_eq ts]
theorem resolve_params_nil_eq : ∀ ps : List Param, O.resolve_params [] ps = ps
  | [] => resolve_params_nil hO _
  | .Param x t :: ps => by rw [resolve_params_cons hO, resolve_nil_eq t, resolve_params_nil_eq ps]
end
end

/-- Without type environments, matching types erase alike, and so do their substitutions. -/
theorem subPair_nil (hV : RespectsValues O) (hO : O.Sound) (sub : List Param) :
    SubPair [] [] sub sub := by
  intro rho t u ps h
  have e := resolve_type_eq hV h
  rw [resolve_nil_eq hO, resolve_nil_eq hO] at e
  rw [← subst_erase sub t, ← subst_erase sub u, e]

section
variable (P : Program) (gt : List Instance) {ta tb : List TypeBinding} {sub1 sub2 : List Param}
  (HS : SubPair ta tb sub1 sub2)

/-- A pair of some of the matches is one of all of them. -/
macro "mem_tac" : tactic => `(tactic| first
  | assumption
  | (simp only [List.mem_append, List.nil_append, List.append_nil, List.append_assoc] at *; simp_all))

open Lean Elab Tactic Meta in
/-- Splits the existentials and conjunctions among the hypotheses, repeatedly. -/
partial def destructExAnd : TacticM Unit := withMainContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    if ty.isAppOf ``Exists || ty.isAppOf ``And then
      let gs ← (← getMainGoal).cases ldecl.fvarId
      replaceMainGoal (gs.toList.map (·.mvarId))
      destructExAnd
      return

/-- Splits the existentials and conjunctions among the hypotheses. -/
elab "destruct_ex" : tactic => destructExAnd

set_option hygiene false in
open Lean Elab Tactic Meta in
/-- Rewrites the types of the subterms that the hypotheses match, in the contexts `c1` and `c2`. -/
elab "pair_rw" : tactic => withMainContext do
  for ldecl in (← getLCtx) do
    if ldecl.isImplementationDetail then continue
    let ty ← instantiateMVars ldecl.type
    let some (_, lhs, _) := ty.eq? | continue
    let fv ← Term.exprToSyntax (mkFVar ldecl.fvarId)
    if lhs.isAppOfArity ``Stainless.Semantics.pair_expr 5 then
      try evalTactic (← `(tactic| simp only [IHE _ (by omega) _ _ _ c1 c2 $fv
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()
      try evalTactic (← `(tactic| simp only [is_error_pair $fv])) catch _ => pure ()
      try evalTactic (← `(tactic| simp only [ctx_vars_pair $fv (CRel.mono hc (fun q hq => by mem_tac))]))
        catch _ => pure ()
      try evalTactic (← `(tactic| simp only [eq_vars_pair _ _ $fv (CRel.mono hc (fun q hq => by mem_tac))]))
        catch _ => pure ()
    else if lhs.isAppOfArity ``Stainless.Semantics.pair_var 3 then
      try evalTactic (← `(tactic| simp only [hc _ _ _ $fv (fun q hq => by mem_tac)])) catch _ => pure ()
    else if lhs.isAppOfArity ``Stainless.Semantics.pair_exprs 5 then
      try evalTactic (← `(tactic| simp only [IHL _ (by omega) _ _ $fv c1 c2
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()
    else if lhs.isAppOfArity ``Stainless.Semantics.pair_entries 5 then
      try evalTactic (← `(tactic| simp only [IHP _ (by omega) _ _ $fv c1 c2
        (CRel.mono hc (fun q hq => by mem_tac))])) catch _ => pure ()
    else if lhs.isAppOfArity ``Stainless.Semantics.pair_type 5 then
      try evalTactic (← `(tactic| simp only [HS _ _ _ _ $fv])) catch _ => pure ()
      try evalTactic (← `(tactic| rw [HS _ _ _ _ $fv])) catch _ => pure ()
    else if lhs.isAppOfArity ``Stainless.Semantics.pair_types 5 then
      try evalTactic (← `(tactic| simp only [HS.types _ _ _ _ $fv])) catch _ => pure ()
      try evalTactic (← `(tactic| rw [HS.types _ _ _ _ $fv])) catch _ => pure ()

include HS in
set_option maxHeartbeats 8000000 in
/-- Matching expressions have one type, in contexts that give the variables that the match pairs
the same types. -/
theorem type_of_pair_all : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ f rho ps c1 c2,
    pair_expr ta tb rho e f = some ps → CRel rho ps c1 c2 →
      type_of P gt sub1 c1 e = type_of P gt sub2 c2 f := by
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s IHE =>
    intro e hs f rho ps c1 c2 h hc
    have IHL : ∀ es : List Expr, sizeOf es < s → ∀ fs xs, pair_exprs ta tb rho es fs = some xs →
        ∀ c1 c2, CRel rho xs c1 c2 → type_of_list P gt sub1 c1 es = type_of_list P gt sub2 c2 fs := by
      intro es
      induction es with
      | nil =>
        intro _ fs xs h c1 c2 _
        cases fs
        · simp [type_of_list]
        · simp [pair_exprs] at h
      | cons a es ihl =>
        intro hes fs xs h c1 c2 hc
        cases fs with
        | nil => simp [pair_exprs] at h
        | cons b fs =>
          simp only [pair_exprs, join_iff] at h
          obtain ⟨xs1, ys1, h1, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec] at hes
          simp only [type_of_list,
            IHE a (by omega) b rho xs1 c1 c2 h1 (hc.mono fun q hq => by simp [hq]),
            ihl (by omega) fs ys1 h2 c1 c2 (hc.mono fun q hq => by simp [hq])]
    have IHP : ∀ es : List ExprPair, sizeOf es < s → ∀ fs xs, pair_entries ta tb rho es fs = some xs →
        ∀ c1 c2, CRel rho xs c1 c2 → ∀ k v,
          type_of_pairs P gt sub1 c1 k v es = type_of_pairs P gt sub2 c2 k v fs := by
      intro es
      induction es with
      | nil =>
        intro _ fs xs h c1 c2 _ k v
        cases fs
        · simp [type_of_pairs]
        · simp [pair_entries] at h
      | cons p es ihp =>
        intro hes fs xs h c1 c2 hc k v
        obtain ⟨a, b⟩ := p
        cases fs with
        | nil => simp [pair_entries] at h
        | cons q fs =>
          obtain ⟨a', b'⟩ := q
          simp only [pair_entries, join_iff] at h
          obtain ⟨xs1, ys1, ⟨xa, xb, ha, hb, rfl⟩, h2, rfl⟩ := h
          simp only [List.cons.sizeOf_spec, ExprPair.ExprPair.sizeOf_spec] at hes
          simp only [type_of_pairs,
            IHE a (by omega) a' rho xa c1 c2 ha (hc.mono fun q hq => by simp [hq]),
            IHE b (by omega) b' rho xb c1 c2 hb (hc.mono fun q hq => by simp [hq]),
            ihp (by omega) fs ys1 h2 c1 c2 (hc.mono fun q hq => by simp [hq]) k v]
    have h0 := h
    cases e <;> (try simp at hs) <;> unfold pair_expr at h <;> (try split at h) <;> (try (cases h; done))
    all_goals (try simp only [join_iff, pairs_if_iff, decide_eq_true_eq, Option.some.injEq] at h)
    all_goals (try destruct_ex)
    all_goals (try subst_vars)
    all_goals unfold type_of
    all_goals (try dsimp only)
    all_goals pair_rw
    all_goals first
      | rfl
      | (rw [IHP _ (by omega) _ _ ‹pair_entries _ _ _ _ _ = some _› c1 c2
          (CRel.mono hc fun q hq => List.mem_append_left _ hq)])
      | (split
         · rename_i t _
           exact IHE _ (by omega) _ _ _ _ _ ‹pair_expr _ _ (IdPair.IdPair _ _ :: _) _ _ = some _›
             (CRel.cons (CRel.mono hc fun q hq => List.mem_append_right _ hq) _ _ t)
         · rfl)
      | (rw [HS.types _ _ _ _ ‹pair_types _ _ _ _ _ = some _›])
      | (rw [HS.params _ _ _ _ ‹pair_params _ _ _ _ _ = some _›,
            IHE _ (by omega) _ _ _ _ _ ‹pair_expr _ _ (bind_pairs _ _ _) _ _ = some _›
              (CRel.binds _ _ _ (pair_params_length ‹pair_params _ _ _ _ _ = some _›)
                (by simp [erase_all_length', subst_types_length, param_types_length,
                  pair_params_length ‹pair_params _ _ _ _ _ = some _›])
                (CRel.mono hc fun q hq => List.mem_append_right _ hq))])

/-- The type of an expression reads only the types of its free variables. -/
theorem type_of_ctx_congr (hV : RespectsValues O) (hO : O.Sound) (sub : List Param) (e : Expr) (c1 c2 : List Param)
    (h : ∀ x, occurs_free x e = true → ctx_type c1 x = ctx_type c2 x) :
    type_of P gt sub c1 e = type_of P gt sub c2 e := by
  obtain ⟨ps, hps, hd⟩ := refl_expr (tys1 := []) (tys2 := []) (fun x => by
    simp [pair_type, bound, lookup_type, pair_shape]) Diag.nil e
  refine type_of_pair_all P gt (subPair_nil hV hO sub) _ e (Nat.lt_succ_self _) e [] ps c1 c2 hps ?_
  intro x y qs hq hm
  simp only [pair_var] at hq
  cases hq
  have hm' := hm _ List.mem_cons_self
  obtain rfl := hd x y hm'
  exact h x (fr_expr hps hm').1

end

/-! ## The captured values that a term reads -/

section
variable (O : Oracle) (P : Program) (gt : List Instance)

/-- The check of a captured value. -/
noncomputable def capOk (v : Value) : Bool :=
  match value_type O P gt v with
  | some t => value_checks O P gt (erase t) v
  | none => false

theorem cc_none_iff (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    captured_ctx O P gt e seen bs = none ↔ ∃ x v, occurs_free x e = true ∧ mem_id x seen = false ∧
      lookup_var bs x = .Ok v ∧ value_type O P gt v = none
  | seen, [] => by simp [captured_ctx, lookup_var]
  | seen, .Binding y v :: rest => by
    have ih := cc_none_iff e (y :: seen) rest
    unfold captured_ctx
    by_cases hc : occurs_free y e = true ∧ ¬ mem_id y seen = true
    · rw [dite_cond_eq_true (eq_true hc)]
      cases hv : value_type O P gt v with
      | none =>
        simp only [true_iff]
        exact ⟨y, v, hc.1, by simpa using hc.2, by simp [lookup_var], hv⟩
      | some t =>
        simp only
        cases hr : captured_ctx O P gt e (y :: seen) rest with
        | none =>
          simp only [true_iff]
          obtain ⟨x, w, h1, h2, h3, h4⟩ := ih.1 hr
          have hxy : x ≠ y := by intro h; subst h; simp [mem_id] at h2
          refine ⟨x, w, h1, ?_, ?_, h4⟩
          · simp [mem_id] at h2; exact h2.2
          · simp [lookup_var, hxy, h3]
        | some C =>
          simp only [reduceCtorEq, false_iff, not_exists, not_and]
          intro x w h1 h2 h3 h4
          by_cases hxy : x = y
          · subst hxy; simp [lookup_var] at h3; subst h3; rw [hv] at h4; cases h4
          · have := ih.2 ⟨x, w, h1, by simp [mem_id, hxy, h2], by simpa [lookup_var, hxy] using h3, h4⟩
            rw [hr] at this; cases this
    · rw [dite_cond_eq_false (eq_false hc), ih]
      constructor
      · rintro ⟨x, w, h1, h2, h3, h4⟩
        have hxy : x ≠ y := by intro h; subst h; simp [mem_id] at h2
        refine ⟨x, w, h1, ?_, by simp [lookup_var, hxy, h3], h4⟩
        simp [mem_id] at h2; exact h2.2
      · rintro ⟨x, w, h1, h2, h3, h4⟩
        by_cases hxy : x = y
        · subst hxy; exact absurd ⟨h1, by simp [h2]⟩ hc
        · exact ⟨x, w, h1, by simp [mem_id, hxy, h2], by simpa [lookup_var, hxy] using h3, h4⟩

theorem cc_type (e : Expr) : ∀ (seen : List Id) (bs : List Binding) (C : List Param),
    captured_ctx O P gt e seen bs = some C → ∀ x, occurs_free x e = true → mem_id x seen = false →
      ctx_type C x = (match lookup_var bs x with | .Ok v => value_type O P gt v | _ => none)
  | seen, [], C, h, x, _, _ => by
    simp only [captured_ctx, Option.some.injEq] at h; subst h; simp [ctx_type, lookup_var]
  | seen, .Binding y v :: rest, C, h, x, hx, hs => by
    unfold captured_ctx at h
    by_cases hc : occurs_free y e = true ∧ ¬ mem_id y seen = true
    · rw [dite_cond_eq_true (eq_true hc)] at h
      cases hv : value_type O P gt v with
      | none => rw [hv] at h; cases h
      | some t =>
        rw [hv] at h
        simp only at h
        cases hr : captured_ctx O P gt e (y :: seen) rest with
        | none => rw [hr] at h; cases h
        | some C' =>
          rw [hr] at h; simp only [Option.some.injEq] at h; subst h
          by_cases hxy : x = y
          · subst hxy; simp [ctx_type, lookup_var, hv]
          · simp only [ctx_type, hxy, dite_false, lookup_var]
            exact cc_type e (y :: seen) rest C' hr x hx (by simp [mem_id, hxy, hs])
    · rw [dite_cond_eq_false (eq_false hc)] at h
      by_cases hxy : x = y
      · subst hxy; exact absurd ⟨hx, by simp [hs]⟩ hc
      · simp only [lookup_var, hxy, dite_false]
        exact cc_type e (y :: seen) rest C h x hx (by simp [mem_id, hxy, hs])

theorem ck_iff (e : Expr) : ∀ (seen : List Id) (bs : List Binding),
    captured_check O P gt e seen bs = true ↔ ∀ x v, occurs_free x e = true → mem_id x seen = false →
      lookup_var bs x = .Ok v → capOk O P gt v = true
  | seen, [] => by simp [captured_check, lookup_var]
  | seen, .Binding y v :: rest => by
    have ih := ck_iff e (y :: seen) rest
    unfold captured_check
    by_cases hc : occurs_free y e = true ∧ ¬ mem_id y seen = true
    · rw [dite_cond_eq_true (eq_true hc), Bool.and_eq_true, ih]
      constructor
      · rintro ⟨h1, h2⟩ x w hx hs hl
        by_cases hxy : x = y
        · subst hxy; simp [lookup_var] at hl; subst hl
          revert h1; unfold capOk; cases value_type O P gt v <;> simp
        · exact h2 x w hx (by simp [mem_id, hxy, hs]) (by simpa [lookup_var, hxy] using hl)
      · intro H
        refine ⟨by
          have := H y v hc.1 (by simpa using hc.2) (by simp [lookup_var])
          revert this; unfold capOk; cases value_type O P gt v <;> simp, ?_⟩
        intro x w hx hs hl
        have hxy : x ≠ y := by intro h; subst h; simp [mem_id] at hs
        simp [mem_id] at hs
        exact H x w hx hs.2 (by simp [lookup_var, hxy, hl])
    · rw [dite_cond_eq_false (eq_false hc), ih]
      constructor
      · intro H x w hx hs hl
        by_cases hxy : x = y
        · subst hxy; exact absurd ⟨hx, by simp [hs]⟩ hc
        · exact H x w hx (by simp [mem_id, hxy, hs]) (by simpa [lookup_var, hxy] using hl)
      · intro H x w hx hs hl
        have hxy : x ≠ y := by intro h; subst h; simp [mem_id] at hs
        simp [mem_id] at hs
        exact H x w hx hs.2 (by simp [lookup_var, hxy, hl])

end

section
variable {O : Oracle} {P : Program} {gt : List Instance}

/-- The values that the paired variables of a match look up alike, as far as the check goes. -/
def LkRel (O : Oracle) (P : Program) (gt : List Instance) (pairs : List IdPair)
    (vars1 vars2 : List Binding) : Prop :=
  ∀ x y, IdPair.IdPair x y ∈ pairs →
    (lookup_var vars1 x = .Stuck ∧ lookup_var vars2 y = .Stuck) ∨
    ∃ v w, lookup_var vars1 x = .Ok v ∧ lookup_var vars2 y = .Ok w ∧
      value_type O P gt v = value_type O P gt w ∧ capOk O P gt v = capOk O P gt w

theorem pair_var_nil {x y : Id} {qs : List IdPair} (h : pair_var [] x y = some qs) :
    qs = [.IdPair x y] := by
  simp [pair_var] at h; exact h.symm

/-- Terms that match read captured values that check alike. -/
theorem cap_rel {tys1 tys2 : List TypeBinding} {e1 e2 : Expr} {pairs : List IdPair}
    {vars1 vars2 : List Binding} (hm : pair_expr tys1 tys2 [] e1 e2 = some pairs) (hR : LkRel O P gt pairs vars1 vars2) :
    (captured_ctx O P gt e1 [] vars1 = none ↔ captured_ctx O P gt e2 [] vars2 = none) ∧
    (∀ C1 C2, captured_ctx O P gt e1 [] vars1 = some C1 → captured_ctx O P gt e2 [] vars2 = some C2 →
      CRel [] pairs C1 C2) ∧
    captured_check O P gt e1 [] vars1 = captured_check O P gt e2 [] vars2 := by
  obtain ⟨cv1, cv2⟩ := cv_expr hm
  have pr1 : ∀ z, occurs_free z e1 = true → ∃ w, IdPair.IdPair z w ∈ pairs ∧ occurs_free w e2 = true := by
    intro z hz
    obtain ⟨w, qs, hp, hq, hw⟩ := cv1 z hz
    rw [pair_var_nil hp] at hq
    exact ⟨w, hq _ (by simp), hw⟩
  have pr2 : ∀ w, occurs_free w e2 = true → ∃ z, IdPair.IdPair z w ∈ pairs ∧ occurs_free z e1 = true := by
    intro w hw
    obtain ⟨z, qs, hp, hq, hz⟩ := cv2 w hw
    rw [pair_var_nil hp] at hq
    exact ⟨z, hq _ (by simp), hz⟩
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, fun C1 C2 h1 h2 => ?_, ?_⟩
  · obtain ⟨x, v, hx, -, hl, hv⟩ := (cc_none_iff O P gt e1 [] vars1).1 h
    obtain ⟨y, hp, hy⟩ := pr1 x hx
    rcases hR x y hp with ⟨h1, -⟩ | ⟨v', w', h1, h2, h3, -⟩
    · rw [hl] at h1; cases h1
    · rw [hl] at h1; cases h1
      exact (cc_none_iff O P gt e2 [] vars2).2 ⟨y, w', hy, rfl, h2, h3 ▸ hv⟩
  · obtain ⟨y, w, hy, -, hl, hv⟩ := (cc_none_iff O P gt e2 [] vars2).1 h
    obtain ⟨x, hp, hx⟩ := pr2 y hy
    rcases hR x y hp with ⟨-, h2⟩ | ⟨v', w', h1, h2, h3, -⟩
    · rw [hl] at h2; cases h2
    · rw [hl] at h2; cases h2
      exact (cc_none_iff O P gt e1 [] vars1).2 ⟨x, v', hx, rfl, h1, h3 ▸ hv⟩
  · intro x y qs hq hm'
    rw [pair_var_nil hq] at hm'
    have hp := hm' (.IdPair x y) (by simp)
    obtain ⟨hx, hy⟩ := fr_expr hm hp
    rw [cc_type O P gt e1 [] vars1 C1 h1 x hx rfl, cc_type O P gt e2 [] vars2 C2 h2 y hy rfl]
    rcases hR x y hp with ⟨a, b⟩ | ⟨v', w', a, b, c, -⟩
    · rw [a, b]
    · rw [a, b]; exact c
  · rw [Bool.eq_iff_iff, ck_iff, ck_iff]
    constructor
    · intro H y w hy _ hl
      obtain ⟨x, hp, hx⟩ := pr2 y hy
      rcases hR x y hp with ⟨-, h2⟩ | ⟨v', w', h1, h2, -, h4⟩
      · rw [hl] at h2; cases h2
      · rw [hl] at h2; cases h2
        rw [← h4]; exact H x v' hx rfl h1
    · intro H x v hx _ hl
      obtain ⟨y, hp, hy⟩ := pr1 x hx
      rcases hR x y hp with ⟨h1, -⟩ | ⟨v', w', h1, h2, -, h4⟩
      · rw [hl] at h1; cases h1
      · rw [hl] at h1; cases h1
        rw [h4]; exact H y w' hy rfl h2

end

/-! ## Equivalent values check alike -/

section
variable {O : Oracle} {P : Program} {gt : List Instance}

/-- Two values have one type and check alike, as far as the check goes. -/
def CVE (O : Oracle) (P : Program) (gt : List Instance) (v w : Value) : Prop :=
  value_type O P gt v = value_type O P gt w ∧ ∀ t, value_checks O P gt t v = value_checks O P gt t w

theorem value_checks_ref (x : Id) (u : Ty) (p : Expr) (v : Value) :
    value_checks O P gt (.RefinementType x u p) v = value_checks O P gt u v := by
  rw [value_checks]

/-- From the types other than refinements to all. -/
theorem vc_lift {v w : Value}
    (h : ∀ t, (∀ x u p, t ≠ .RefinementType x u p) →
      value_checks O P gt t v = value_checks O P gt t w) :
    ∀ t, value_checks O P gt t v = value_checks O P gt t w
  | .RefinementType x u p => by rw [value_checks_ref, value_checks_ref]; exact vc_lift h u
  | .IntegerType | .BooleanType | .UnitType | .CharType | .RealType | .StringType
  | .BVType _ _ | .FPType _ _ | .RoundingModeType | .TypeParameter _ | .TupleType _ | .SetType _
  | .BagType _ | .MapType _ _ | .FunctionType _ _ | .ADTType _ _ | .PropType | .PiType _ _
  | .SigmaType _ _ | .ArrayType _ => h _ (by intros; simp)

theorem capOk_eq {v w : Value} (h : CVE O P gt v w) : capOk O P gt v = capOk O P gt w := by
  unfold capOk; rw [h.1]; cases value_type O P gt w <;> simp [h.2]

theorem vs_rel {n : Nat} (IH : ∀ v w, sizeOf v < n → EV v w → CVE O P gt v w) :
    ∀ xs ys : List Value, sizeOf xs < n → EVs xs ys →
      value_types O P gt xs = value_types O P gt ys ∧
      (∀ ts, values_check O P gt ts xs = values_check O P gt ts ys) ∧
      (∀ t, all_check O P gt t xs = all_check O P gt t ys)
  | [], [], _, _ => by
    refine ⟨rfl, fun ts => ?_, fun t => rfl⟩
    cases ts <;> rfl
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | x :: xs, y :: ys, hs, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [List.cons.sizeOf_spec] at hs
    have h1 := IH x y (by omega) h.1
    have h2 := vs_rel IH xs ys (by omega) h.2
    refine ⟨?_, fun ts => ?_, fun t => ?_⟩
    · rw [value_types, value_types, h1.1, h2.1]
    · cases ts with
      | nil => simp [values_check]
      | cons t ts => rw [values_check, values_check, h1.2, h2.2.1]
    · rw [all_check, all_check, h1.2, h2.2.2]

theorem bag_rel {n : Nat} (IH : ∀ v w, sizeOf v < n → EV v w → CVE O P gt v w) :
    ∀ xs ys : List BagEntry, sizeOf xs < n → EB xs ys →
      ∀ t, bag_check O P gt t xs = bag_check O P gt t ys
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, h, _ => by simp [EB] at h
  | _ :: _, [], _, h, _ => by cases ‹BagEntry›; simp [EB] at h
  | .BagEntry x a :: xs, .BagEntry y b :: ys, hs, h, t => by
    simp only [EB, bag_cons, Bool.and_eq_true] at h
    simp only [List.cons.sizeOf_spec, BagEntry.BagEntry.sizeOf_spec] at hs
    rw [bag_check, bag_check, (IH x y (by omega) h.1.2).2, bag_rel IH xs ys (by omega) h.2]

theorem map_rel {n : Nat} (IH : ∀ v w, sizeOf v < n → EV v w → CVE O P gt v w) :
    ∀ xs ys : List MapEntry, sizeOf xs < n → EM xs ys →
      ∀ k t, map_check O P gt k t xs = map_check O P gt k t ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, h, _, _ => by simp [EM] at h
  | _ :: _, [], _, h, _, _ => by cases ‹MapEntry›; simp [EM] at h
  | .MapEntry a x :: xs, .MapEntry b y :: ys, hs, h, k, t => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    simp only [List.cons.sizeOf_spec, MapEntry.MapEntry.sizeOf_spec] at hs
    rw [map_check, map_check, (IH a b (by omega) h.1.1).2, (IH x y (by omega) h.1.2).2,
      map_rel IH xs ys (by omega) h.2]

end

section
variable {O : Oracle} (hV : RespectsValues O) (hO : O.Sound) (P : Program) (gt : List Instance)
include hV hO

/-- The variables that a closure's lambda reads have values that check alike, by those of
smaller values. -/
theorem lk_rel {n : Nat} (IH : ∀ v w, sizeOf v < n → EV v w → CVE O P gt v w)
    {pairs : List IdPair} {vars1 vars2 : List Binding} (hs : sizeOf vars1 < n)
    (hc : equiv_captures pairs vars1 vars2 = true) : LkRel O P gt pairs vars1 vars2 := by
  intro x y hxy
  have hl := (captures_iff _ _ _).1 hc x y hxy
  rw [lookup_eq] at hl
  revert hl
  rcases h1 : lookup_var vars1 x with v' | _ | _ <;> rcases h2 : lookup_var vars2 y with w' | _ | _ <;>
    simp [lk]
  intro hev
  have := IH v' w' (by have := lookup_size h1; omega) hev
  exact ⟨this.1, capOk_eq this⟩

set_option maxHeartbeats 1000000 in
/-- Equivalent values have one type and check alike, as far as the check goes. -/
theorem ev_ve_k : ∀ n v w, sizeOf v < n → EV v w → CVE O P gt v w
  | 0, _, _, hs, _ => absurd hs (Nat.not_lt_zero _)
  | n + 1, v, w, hs, h => by
    have IH := ev_ve_k n
    revert hs
    refine eqv_elim (motive := fun v w => sizeOf v < n + 1 → CVE O P gt v w) v w h ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro v _ _; exact ⟨rfl, fun _ => rfl⟩
    · intro vs ws hvs hs
      simp only [Value.TupleV.sizeOf_spec] at hs
      have hr := vs_rel IH vs ws (by omega) hvs
      refine ⟨by simp only [value_type, hr.1], vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp only [hr.2.1]) <;> (try simp [base_value])
      all_goals exact absurd rfl (hnr _ _ _)
    · intro ps b ta vars qs c tb vars2 pairs hj hcap hs
      simp only [Value.ClosureV.sizeOf_spec, Env.Env.sizeOf_spec] at hs
      have hm : pair_expr ta tb [] (.Lambda ps b) (.Lambda qs c) = some pairs := by
        unfold pair_expr; exact hj
      obtain ⟨xs, ys, hp, hb, rfl⟩ := join_some hj
      obtain ⟨cn, crel, cck⟩ := cap_rel hm (lk_rel hV hO P gt IH (by omega) hcap)
      have HS := subPair_env hV hO ta tb
      have hts := HS.params ps qs [] xs hp
      have hvt : value_type O P gt (.ClosureV ps b (.Env ta vars)) =
          value_type O P gt (.ClosureV qs c (.Env tb vars2)) := by
        simp only [value_type]
        rw [hts]
        cases h1 : captured_ctx O P gt (.Lambda ps b) [] vars with
        | none => rw [cn.1 h1]
        | some C1 =>
          cases h2 : captured_ctx O P gt (.Lambda qs c) [] vars2 with
          | none => rw [cn.2 h2] at h1; cases h1
          | some C2 =>
            simp only
            rw [← hts, type_of_pair_all P gt HS _ b (Nat.lt_succ_self _) c _ ys _ _ hb
              (CRel.binds ps qs _ (pair_params_length hp)
                (by simp [erase_all_length', subst_types_length, param_types_length,
                  pair_params_length hp])
                ((crel C1 C2 h1 h2).mono fun q hq => by simp [hq])), hts]
      refine ⟨hvt, vc_lift fun t hnr => ?_⟩
      cases t <;> simp only [value_checks]
      case FunctionType ts u => rw [hvt, cck]
      case RefinementType => exact absurd rfl (hnr _ _ _)
      all_goals simp [base_value]
    · intro t u xs ys he hvs hs
      simp only [Value.SetV.sizeOf_spec] at hs
      have hr := vs_rel IH xs ys (by omega) hvs
      refine ⟨by simp only [value_type, he], vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp only [hr.2.2]) <;> (try simp [base_value])
      all_goals exact absurd rfl (hnr _ _ _)
    · intro t u xs ys he hvs hs
      simp only [Value.BagV.sizeOf_spec] at hs
      have hr := bag_rel IH xs ys (by omega) hvs
      refine ⟨by simp only [value_type, he], vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp only [hr]) <;> (try simp [base_value])
      all_goals exact absurd rfl (hnr _ _ _)
    · intro k t k2 t2 xs ys d e hk ht hvs hd hs
      simp only [Value.MapV.sizeOf_spec] at hs
      have hr := map_rel IH xs ys (by omega) hvs
      have hde := IH d e (by omega) hd
      refine ⟨by simp only [value_type, hk, ht], vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp only [hr, hde.2]) <;> (try simp [base_value])
      all_goals exact absurd rfl (hnr _ _ _)
    · intro c tps vs ws hvs hs
      simp only [Value.ADTV.sizeOf_spec] at hs
      have hr := vs_rel IH vs ws (by omega) hvs
      refine ⟨rfl, vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp [base_value])
      case ADTType s tps' =>
        cases P
        rw [value_checks, value_checks]
        split <;> (try simp only [hr.2.1])
      case RefinementType => exact absurd rfl (hnr _ _ _)
    · intro vs ws _ _
      refine ⟨by simp only [value_type], vc_lift fun t hnr => ?_⟩
      cases t <;> (try simp only [value_checks]) <;> (try simp [base_value])
      all_goals exact absurd rfl (hnr _ _ _)
    · intro t ta vars u tb vars2 pairs hm hcap hs
      simp only [Value.PropV.sizeOf_spec, Env.Env.sizeOf_spec] at hs
      obtain ⟨cn, crel, cck⟩ := cap_rel hm (lk_rel hV hO P gt IH (by omega) hcap)
      refine ⟨rfl, vc_lift fun t' hnr => ?_⟩
      cases t' <;> (try simp only [value_checks]) <;> (try simp [base_value])
      case RefinementType => exact absurd rfl (hnr _ _ _)
      case PropType =>
        cases h1 : captured_ctx O P gt t [] vars with
        | none => rw [cn.1 h1]
        | some C1 =>
          cases h2 : captured_ctx O P gt u [] vars2 with
          | none => rw [cn.2 h2] at h1; cases h1
          | some C2 =>
            simp only [ctx_vars_pair hm (crel C1 C2 h1 h2), cck]

/-- Equivalent values have one type and check alike, as far as the check goes. -/
theorem ev_ve {v w : Value} (h : EV v w) : CVE O P gt v w :=
  ev_ve_k hV hO P gt _ v w (Nat.lt_succ_self _) h

end

/-- Admissibility reads only the erasure of the type. -/
theorem admissible_erase {O : Oracle} {P : Program} {t u : Ty} {v : Value} (h : erase t = erase u) :
    admissible O P t v = admissible O P u v := by
  unfold admissible; rw [h]

/-- Equivalent values are admissible alike. -/
theorem admissible_ev {O : Oracle} (hV : RespectsValues O) (hO : O.Sound) (P : Program) (t : Ty)
    {v w : Value} (h : EV v w) : admissible O P t v = admissible O P t w := by
  simp only [admissible]
  congr 1
  apply propext
  constructor <;> rintro ⟨gt, hg⟩ <;> refine ⟨gt, ?_⟩ <;>
    simpa [(ev_ve hV hO P gt h).2] using hg

end Stainless.Equivalent
