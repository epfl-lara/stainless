/- Copyright 2009-2026 EPFL, Lausanne -/
import Lean
import Stainless.Semantics
import Stainless.Canon

open Lean Elab Tactic Meta in
/-- Splits every conjunction among the hypotheses. -/
partial def splitAndsCore : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    for d in (← getLCtx) do
      if d.isImplementationDetail then continue
      let ty ← whnfR (← instantiateMVars d.type)
      if ty.isAppOfArity ``And 2 then
        let gs ← g.cases d.fvarId
        replaceMainGoal (gs.map (·.mvarId)).toList
        splitAndsCore
        return

/-- Splits every conjunction among the hypotheses, as Mathlib's `casesm* _ ∧ _`. -/
elab "split_ands" : tactic => splitAndsCore

/-!
# Equivalent values

Inox's semantics defines when two expressions match, up to the names of their bound variables
(`pair_expr`), and when two values are equivalent (`equiv_value`): closures whose lambdas match,
in environments that give equivalent values to the free variables that the match pairs. This
file proves, for Stainless's expressions, patterns and values, that an expression matches
itself, pairing its free variables with themselves (`refl_expr`), so that a value is equivalent
to itself (`eqv_refl`), and states the equivalence of two environments on the variables that a
match pairs (`Rel`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-! ## Pairs of variables -/

@[simp] theorem append_pairs_eq (xs ys : List IdPair) : append_pairs xs ys = xs ++ ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [append_pairs, ih]

theorem join_some {a b : Option (List IdPair)} {ps : List IdPair}
    (h : join_pairs a b = some ps) : ∃ xs ys, a = some xs ∧ b = some ys ∧ ps = xs ++ ys := by
  cases a <;> cases b <;> simp [join_pairs] at h
  exact ⟨_, _, rfl, rfl, h.symm⟩

@[simp] theorem join_some_some (xs ys : List IdPair) :
    join_pairs (some xs) (some ys) = some (xs ++ ys) := by simp [join_pairs]

theorem pairs_if_some {c : Bool} {ps : List IdPair} (h : pairs_if c = some ps) :
    c = true ∧ ps = [] := by
  unfold pairs_if at h; split at h <;> simp_all

@[simp] theorem pairs_if_true : pairs_if true = some [] := by simp [pairs_if]

@[simp] theorem same_binder_refl (b : Option Id) : same_binder b b = true := by
  cases b <;> simp [same_binder]

theorem bind_pairs_append (ps qs : List Param) (pre rho : List IdPair) :
    bind_pairs ps qs (pre ++ rho) = bind_pairs ps qs pre ++ rho := by
  induction ps generalizing qs with
  | nil => simp [bind_pairs]
  | cons p ps ih =>
    cases p; cases qs with
    | nil => simp [bind_pairs]
    | cons q qs => cases q; simp [bind_pairs, ih]

theorem bind_pairs_seq_append (ps qs : List Param) (pre rho : List IdPair) :
    bind_pairs_seq ps qs (pre ++ rho) = bind_pairs_seq ps qs pre ++ rho := by
  induction ps generalizing qs pre with
  | nil => simp [bind_pairs_seq]
  | cons p ps ih =>
    cases p; cases qs with
    | nil => simp [bind_pairs_seq]
    | cons q qs => cases q; simp only [bind_pairs_seq]; exact ih qs (_ :: pre)

/-! ## Types in their environments

Two bound type parameters match when the types they are bound to do, in their environments, with
the pairs of that match forgotten; a bound type parameter matches another type when the type it is
bound to does without pairing any variable. So the match of a type parameter pairs no variables,
and doesn't depend on the binders. -/

variable {tys1 tys2 : List TypeBinding}

/-- A match that fails or pairs no variables. -/
def Flat (a : Option (List IdPair)) : Prop := a = none ∨ a = some []

theorem Flat.forget (p : Option (List IdPair)) : Flat (forget_pairs p) := by
  cases p <;> simp [forget_pairs, Flat]

theorem Flat.closed (p : Option (List IdPair)) : Flat (closed_pairs p) := by
  unfold closed_pairs; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem Flat.pairs_if (c : Bool) : Flat (Semantics.pairs_if c) := by
  unfold Semantics.pairs_if; split
  · exact Or.inr rfl
  · exact Or.inl rfl

theorem Flat.unfold_left : ∀ (bs tys2 : List TypeBinding) (t u : Ty),
    Flat (pair_unfold_left bs tys2 t u)
  | [], _, _, _ => by simp only [pair_unfold_left]; exact Or.inl rfl
  | .TypeBinding _ _ _ :: rest, tys2, t, u => by
    simp only [pair_unfold_left]; split
    · exact Flat.closed _
    · exact Flat.unfold_left rest tys2 t u

theorem Flat.unfold_right (tys1 : List TypeBinding) : ∀ (bs : List TypeBinding) (t u : Ty),
    Flat (pair_unfold_right tys1 bs t u)
  | [], _, _ => by simp only [pair_unfold_right]; exact Or.inl rfl
  | .TypeBinding _ _ _ :: rest, t, u => by
    simp only [pair_unfold_right]; split
    · exact Flat.closed _
    · exact Flat.unfold_right tys1 rest t u

theorem Flat.bound_right (tenv : List TypeBinding) (t : Ty) : ∀ (bs : List TypeBinding) (u : Ty),
    Flat (pair_bound_right tenv t bs u)
  | [], _ => by simp only [pair_bound_right]; exact Or.inl rfl
  | .TypeBinding _ _ _ :: rest, u => by
    simp only [pair_bound_right]; split
    · exact Flat.forget _
    · exact Flat.bound_right tenv t rest u

theorem Flat.bound_left : ∀ (bs tys2 : List TypeBinding) (t u : Ty),
    Flat (pair_bound_left bs tys2 t u)
  | [], _, _, _ => by simp only [pair_bound_left]; exact Or.inl rfl
  | .TypeBinding _ _ _ :: rest, tys2, t, u => by
    simp only [pair_bound_left]; split
    · exact Flat.bound_right _ _ _ _
    · exact Flat.bound_left rest tys2 t u

theorem bound_tp {tys : List TypeBinding} {t : Ty} (h : bound tys t = true) :
    ∃ x, t = .TypeParameter x := by
  cases t <;> simp [bound] at h ⊢

theorem not_bound {tys : List TypeBinding} {t : Ty} (h : ∀ x, t ≠ .TypeParameter x) :
    bound tys t = false := by
  cases t <;> simp [bound] at h ⊢

theorem bound_iff {tys : List TypeBinding} {x : Id} :
    bound tys (.TypeParameter x) = true ↔
      ∃ a u uenv, lookup_type tys x = some (.TypeBinding a u uenv) := by
  simp only [bound]
  cases hl : lookup_type tys x with
  | none => simp
  | some b => cases b with | TypeBinding a u uenv => simp

theorem bound_none {tys : List TypeBinding} {x : Id} (h : lookup_type tys x = none) :
    bound tys (.TypeParameter x) = false := by
  simp [bound, h]

/-- A match of types unfolds the bound type parameters. -/
theorem pair_type_unfold (tys1 tys2 : List TypeBinding) (rho : List IdPair) (t u : Ty) :
    pair_type tys1 tys2 rho t u =
      if bound tys1 t = true then
        (if bound tys2 u = true then pair_bound_left tys1 tys2 t u
        else pair_unfold_left tys1 tys2 t u)
      else if bound tys2 u = true then pair_unfold_right tys1 tys2 t u
      else pair_shape tys1 tys2 rho t u := by
  rw [pair_type]; simp only [dite_eq_ite]

/-- Two type parameters that neither environment binds match when they are the same. -/
theorem pair_shape_tp (tys1 tys2 : List TypeBinding) (rho : List IdPair) (x y : Id) :
    pair_shape tys1 tys2 rho (.TypeParameter x) (.TypeParameter y) = pairs_if (decide (x = y)) := by
  rw [pair_shape]

/-- The shape of a type that isn't a type parameter, matched with a type parameter, fails. -/
theorem pair_shape_tp_right (tys1 tys2 : List TypeBinding) (rho : List IdPair) (t : Ty) (y : Id)
    (ht : ∀ x, t ≠ .TypeParameter x) : pair_shape tys1 tys2 rho t (.TypeParameter y) = none := by
  cases t <;> first | (exact absurd rfl (ht _)) | (rw [pair_shape] <;> simp)

theorem pair_shape_tp_left (tys1 tys2 : List TypeBinding) (rho : List IdPair) (x : Id) (u : Ty)
    (hu : ∀ y, u ≠ .TypeParameter y) : pair_shape tys1 tys2 rho (.TypeParameter x) u = none := by
  cases u <;> first | (exact absurd rfl (hu _)) | (rw [pair_shape] <;> simp)

/-- The match of a type parameter with a type pairs no variables. -/
theorem Flat.tp_left (tys1 tys2 : List TypeBinding) (rho : List IdPair) (x : Id) (u : Ty) :
    Flat (pair_type tys1 tys2 rho (.TypeParameter x) u) := by
  rw [pair_type_unfold]
  split
  · split
    · exact Flat.bound_left _ _ _ _
    · exact Flat.unfold_left _ _ _ _
  split
  · exact Flat.unfold_right _ _ _ _
  by_cases hu : ∃ y, u = .TypeParameter y
  · obtain ⟨y, rfl⟩ := hu; rw [pair_shape_tp]; exact Flat.pairs_if _
  · rw [pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)]; exact Or.inl rfl

theorem Flat.tp_right (tys1 tys2 : List TypeBinding) (rho : List IdPair) (t : Ty) (y : Id) :
    Flat (pair_type tys1 tys2 rho t (.TypeParameter y)) := by
  by_cases ht : ∃ x, t = .TypeParameter x
  · obtain ⟨x, rfl⟩ := ht; exact Flat.tp_left _ _ _ _ _
  rw [pair_type_unfold, not_bound (fun x h => ht ⟨x, h⟩)]
  simp only [Bool.false_eq_true, if_false]
  split
  · exact Flat.unfold_right _ _ _ _
  · rw [pair_shape_tp_right _ _ _ _ _ (fun x h => ht ⟨x, h⟩)]; exact Or.inl rfl

/-- The match of a type parameter doesn't depend on the binders. -/
theorem pair_type_tp_left (tys1 tys2 : List TypeBinding) (rho rho' : List IdPair) (x : Id)
    (u : Ty) : pair_type tys1 tys2 rho (.TypeParameter x) u =
      pair_type tys1 tys2 rho' (.TypeParameter x) u := by
  rw [pair_type_unfold, pair_type_unfold]
  split
  · rfl
  split
  · rfl
  by_cases hu : ∃ y, u = .TypeParameter y
  · obtain ⟨y, rfl⟩ := hu; rw [pair_shape_tp, pair_shape_tp]
  · rw [pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩),
      pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)]

theorem pair_type_tp_right (tys1 tys2 : List TypeBinding) (rho rho' : List IdPair) (t : Ty)
    (y : Id) : pair_type tys1 tys2 rho t (.TypeParameter y) =
      pair_type tys1 tys2 rho' t (.TypeParameter y) := by
  by_cases ht : ∃ x, t = .TypeParameter x
  · obtain ⟨x, rfl⟩ := ht; exact pair_type_tp_left _ _ _ _ _ _
  rw [pair_type_unfold, pair_type_unfold, not_bound (fun x h => ht ⟨x, h⟩)]
  simp only [Bool.false_eq_true, if_false]
  split
  · rfl
  rw [pair_shape_tp_right _ _ _ _ _ (fun x h => ht ⟨x, h⟩),
    pair_shape_tp_right _ _ _ _ _ (fun x h => ht ⟨x, h⟩)]

/-- The match of a type that isn't a type parameter with one that no environment binds is that
of their shapes. -/
theorem pair_type_shape {rho : List IdPair} {t u : Ty} (ht : ∀ x, t ≠ .TypeParameter x)
    (hu : bound tys2 u = false) : pair_type tys1 tys2 rho t u = pair_shape tys1 tys2 rho t u := by
  rw [pair_type_unfold, not_bound ht, hu]; rfl

/-! ## Sizes of the parts of terms -/

theorem param_size {x : Id} {t : Ty} {ps : List Param} (h : Param.Param x t ∈ ps) :
    sizeOf t < sizeOf ps := by
  have := List.sizeOf_lt_of_mem h
  rw [Param.Param.sizeOf_spec] at this
  omega

theorem pair_size {a b : Expr} {es : List ExprPair} (h : ExprPair.ExprPair a b ∈ es) :
    sizeOf a < sizeOf es ∧ sizeOf b < sizeOf es := by
  have := List.sizeOf_lt_of_mem h
  rw [ExprPair.ExprPair.sizeOf_spec] at this
  omega

theorem entry_size {i : Int} {e : Expr} {es : List ArrayEntry} (h : ArrayEntry.ArrayEntry i e ∈ es) :
    sizeOf e < sizeOf es := by
  have := List.sizeOf_lt_of_mem h
  rw [ArrayEntry.ArrayEntry.sizeOf_spec] at this
  omega

theorem case_size {p : Pattern} {g : Option Expr} {r : Expr} {cs : List MatchCase}
    (h : MatchCase.MatchCase p g r ∈ cs) :
    sizeOf p < sizeOf cs ∧ sizeOf g < sizeOf cs ∧ sizeOf r < sizeOf cs := by
  have := List.sizeOf_lt_of_mem h
  rw [MatchCase.MatchCase.sizeOf_spec] at this
  omega

theorem guard_size {g : Option Expr} {e : Expr} (h : g = some e) : sizeOf e < sizeOf g := by
  subst h; simp

/-! ## Matching under fewer binders

A match under the binders `pre ++ rho` is one under `pre`, whose free pairs are those of the
first, or pairs that `rho` binds. -/

/-- The pairs `ps0` are paired by `rho`, or free for it and among `ps`. -/
def Cov (rho ps ps0 : List IdPair) : Prop :=
  ∀ x y, IdPair.IdPair x y ∈ ps0 → ∃ qs, pair_var rho x y = some qs ∧ ∀ q ∈ qs, q ∈ ps

/-- Where `a` matches, `a0` does, with pairs that `rho` covers. -/
def Restr (rho : List IdPair) (a a0 : Option (List IdPair)) : Prop :=
  ∀ xs, a = some xs → ∃ xs0, a0 = some xs0 ∧ Cov rho xs xs0

theorem Restr.none {rho : List IdPair} {a0 : Option (List IdPair)} : Restr rho none a0 := by
  intro xs h; cases h

theorem Restr.nil {rho : List IdPair} : Restr rho (some []) (some []) := by
  intro xs h; exact ⟨[], rfl, by intro x y hm; cases hm⟩

theorem Restr.pairs_if {rho : List IdPair} (c : Bool) : Restr rho (pairs_if c) (pairs_if c) := by
  intro xs h
  obtain ⟨rfl, rfl⟩ := pairs_if_some h
  exact ⟨[], by simp, by intro x y hm; cases hm⟩

theorem Restr.flat {rho : List IdPair} {a : Option (List IdPair)} (h : Flat a) :
    Restr rho a a := by
  rcases h with rfl | rfl
  · exact Restr.none
  · exact Restr.nil

theorem Restr.join {rho : List IdPair} {a b a0 b0 : Option (List IdPair)}
    (ha : Restr rho a a0) (hb : Restr rho b b0) :
      Restr rho (join_pairs a b) (join_pairs a0 b0) := by
  intro ps h
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  obtain ⟨xs0, rfl, hx⟩ := ha _ rfl
  obtain ⟨ys0, rfl, hy⟩ := hb _ rfl
  refine ⟨xs0 ++ ys0, by simp, ?_⟩
  intro x y hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨qs, h1, h2⟩ := hx x y hm
    exact ⟨qs, h1, fun q hq => List.mem_append_left _ (h2 q hq)⟩
  · obtain ⟨qs, h1, h2⟩ := hy x y hm
    exact ⟨qs, h1, fun q hq => List.mem_append_right _ (h2 q hq)⟩

theorem Restr.var (pre rho : List IdPair) (x y : Id) :
    Restr rho (pair_var (pre ++ rho) x y) (pair_var pre x y) := by
  induction pre with
  | nil =>
    intro ps h
    refine ⟨[.IdPair x y], by simp [pair_var], ?_⟩
    intro x' y' hm
    simp at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨ps, h, fun q hq => hq⟩
  | cons p pre ih =>
    cases p with
    | IdPair a b =>
      simp only [List.cons_append, pair_var]
      split
      · exact Restr.pairs_if _
      · split
        · exact Restr.none
        · exact ih

theorem restr_exprs {rho : List IdPair} : ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f)) →
    Restr rho (pair_exprs tys1 tys2 (pre ++ rho) es fs) (pair_exprs tys1 tys2 pre es fs)
  | [], [], _, _ => by simp only [pair_exprs]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Restr.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Restr.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    exact Restr.join (h e List.mem_cons_self pre f)
      (restr_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem restr_entries {rho : List IdPair} : ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) a f) (pair_expr tys1 tys2 pre a f)) ∧
      (∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) b f) (pair_expr tys1 tys2 pre b f))) →
    Restr rho (pair_entries tys1 tys2 (pre ++ rho) es fs) (pair_entries tys1 tys2 pre es fs)
  | [], [], _, _ => by simp only [pair_entries]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Restr.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Restr.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Restr.join (Restr.join (h1.1 pre c) (h1.2 pre d))
      (restr_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem restr_types {rho : List IdPair} : ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Restr rho (pair_type tys1 tys2 (pre ++ rho) t u) (pair_type tys1 tys2 pre t u)) →
    Restr rho (pair_types tys1 tys2 (pre ++ rho) ts us) (pair_types tys1 tys2 pre ts us)
  | [], [], _, _ => by simp only [pair_types]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Restr.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Restr.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    exact Restr.join (h t List.mem_cons_self pre u)
      (restr_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem restr_params {rho : List IdPair} : ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps →
      ∀ pre u, Restr rho (pair_type tys1 tys2 (pre ++ rho) t u) (pair_type tys1 tys2 pre t u)) →
    Restr rho (pair_params tys1 tys2 (pre ++ rho) ps qs) (pair_params tys1 tys2 pre ps qs)
  | [], [], _, _ => by simp only [pair_params]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Restr.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Restr.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    exact Restr.join (h x t List.mem_cons_self pre u)
      (restr_params ps qs (.IdPair x y :: pre) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

theorem restr_array_entries {rho : List IdPair} : ∀ (es fs : List ArrayEntry) (pre : List IdPair),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es →
      ∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f)) →
    Restr rho (pair_array_entries tys1 tys2 (pre ++ rho) es fs) (pair_array_entries tys1 tys2 pre es fs)
  | [], [], _, _ => by simp only [pair_array_entries]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_array_entries]; exact Restr.none
  | .ArrayEntry _ _ :: _, [], _, _ => by simp only [pair_array_entries]; exact Restr.none
  | .ArrayEntry i e :: es, .ArrayEntry j g :: fs, pre, h => by
    simp only [pair_array_entries]
    exact Restr.join (Restr.pairs_if _) (Restr.join (h i e List.mem_cons_self pre g)
      (restr_array_entries es fs pre fun i a ha => h i a (List.mem_cons_of_mem _ ha)))

theorem pair_binder_append (b c : Option Id) (pre rho : List IdPair) :
    pair_binder b c (pre ++ rho) = pair_binder b c pre ++ rho := by
  cases b <;> cases c <;> simp [pair_binder]

/-- What `restr_all` proves of a pattern: it matches under fewer binders, and binds the same
variables before them. -/
def PatRestr (tys1 tys2 : List TypeBinding) (rho : List IdPair) (p : Pattern) : Prop :=
  (∀ pre q, Restr rho (pair_pattern tys1 tys2 (pre ++ rho) p q) (pair_pattern tys1 tys2 pre p q)) ∧
  (∀ pre q, binder_pairs p q (pre ++ rho) = binder_pairs p q pre ++ rho)

theorem restr_patterns {rho : List IdPair} : ∀ (ps qs : List Pattern) (pre : List IdPair),
    (∀ p ∈ ps, PatRestr tys1 tys2 rho p) →
    Restr rho (pair_patterns tys1 tys2 (pre ++ rho) ps qs) (pair_patterns tys1 tys2 pre ps qs)
  | [], [], _, _ => by simp only [pair_patterns]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_patterns]; exact Restr.none
  | _ :: _, [], _, _ => by simp only [pair_patterns]; exact Restr.none
  | p :: ps, q :: qs, pre, h => by
    simp only [pair_patterns]
    exact Restr.join ((h p List.mem_cons_self).1 pre q)
      (restr_patterns ps qs pre fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem binders_append {rho : List IdPair} : ∀ (ps qs : List Pattern) (pre : List IdPair),
    (∀ p ∈ ps, PatRestr tys1 tys2 rho p) →
    binders_pairs ps qs (pre ++ rho) = binders_pairs ps qs pre ++ rho
  | [], _, _, _ => by simp [binders_pairs]
  | _ :: _, [], _, _ => by simp [binders_pairs]
  | p :: ps, q :: qs, pre, h => by
    simp only [binders_pairs]
    rw [binders_append ps qs pre fun a ha => h a (List.mem_cons_of_mem _ ha)]
    exact (h p List.mem_cons_self).2 _ q

theorem restr_guard {rho : List IdPair} (g h : Option Expr) (pre : List IdPair)
    (hg : ∀ e, g = some e → ∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f)) :
    Restr rho (pair_guard tys1 tys2 (pre ++ rho) g h) (pair_guard tys1 tys2 pre g h) := by
  cases g <;> cases h <;> simp only [pair_guard]
  all_goals first | exact Restr.nil | exact Restr.none | exact hg _ rfl _ _

theorem restr_cases {rho : List IdPair} : ∀ (cs ds : List MatchCase) (pre : List IdPair),
    (∀ p g r, MatchCase.MatchCase p g r ∈ cs → PatRestr tys1 tys2 rho p ∧
      (∀ e, g = some e → ∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f)) ∧
      (∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) r f) (pair_expr tys1 tys2 pre r f))) →
    Restr rho (pair_cases tys1 tys2 (pre ++ rho) cs ds) (pair_cases tys1 tys2 pre cs ds)
  | [], [], _, _ => by simp only [pair_cases]; exact Restr.nil
  | [], _ :: _, _, _ => by simp only [pair_cases]; exact Restr.none
  | .MatchCase _ _ _ :: _, [], _, _ => by simp only [pair_cases]; exact Restr.none
  | .MatchCase p g r :: cs, .MatchCase q g' r' :: ds, pre, h => by
    simp only [pair_cases]
    obtain ⟨hp, hg, hr⟩ := h p g r List.mem_cons_self
    rw [hp.2 pre q]
    exact Restr.join (hp.1 pre q) (Restr.join (restr_guard g g' _ hg) (Restr.join (hr _ r')
      (restr_cases cs ds pre fun a b c ha => h a b c (List.mem_cons_of_mem _ ha))))

set_option hygiene false in
/-- One step of `restr_all`: the subterms are smaller than `s`. -/
macro "restr_auto" : tactic => `(tactic| repeat' (first
  | exact Restr.none
  | exact Restr.nil
  | exact Restr.pairs_if _
  | exact Restr.var _ _ _ _
  | exact Restr.flat (Flat.bound_left _ _ _ _)
  | exact ih.1 _ (by omega) _ _
  | exact ih.2.1 _ (by omega) _ _
  | exact (ih.2.2 _ (by omega)).1 _ _
  | exact ih.1 _ (by omega) (_ :: _) _
  | (rw [bind_pairs_append]; exact ih.1 _ (by omega) _ _)
  | (rw [bind_pairs_append]; exact ih.2.1 _ (by omega) _ _)
  | (rw [bind_pairs_seq_append]; exact ih.2.1 _ (by omega) _ _)
  | exact restr_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact restr_types _ _ _ fun a ha => ih.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact restr_params _ _ _ fun x t ha => ih.2.1 t (by have := param_size ha; omega)
  | exact restr_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size ha; omega), ih.1 b (by have := pair_size ha; omega)⟩
  | exact restr_array_entries _ _ _ fun i a ha => ih.1 a (by have := entry_size ha; omega)
  | exact restr_patterns _ _ _ fun a ha => ih.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact restr_cases _ _ _ fun p g r ha =>
      ⟨ih.2.2 p (by have := case_size ha; omega),
       fun e he => ih.1 e (by have := case_size ha; have := guard_size he; omega),
       ih.1 r (by have := case_size ha; omega)⟩
  | apply Restr.join))

theorem restr_all (rho : List IdPair) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s →
      ∀ pre f, Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f)) ∧
    (∀ t : Ty, sizeOf t < s →
      ∀ pre u, Restr rho (pair_type tys1 tys2 (pre ++ rho) t u) (pair_type tys1 tys2 pre t u)) ∧
    (∀ p : Pattern, sizeOf p < s → PatRestr tys1 tys2 rho p) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega, fun p hs => by omega⟩
  | succ s ih =>
    refine ⟨?_, ?_, ?_⟩
    · intro e hs pre f
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> split <;> restr_auto
    · intro t hs pre u
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht
        rw [pair_type_tp_left _ _ (pre ++ rho) pre]
        exact Restr.flat (Flat.tp_left _ _ _ _ _)
      have hb1 := not_bound (tys := tys1) (fun x h => ht ⟨x, h⟩)
      rw [pair_type_unfold, pair_type_unfold, hb1]
      simp only [Bool.false_eq_true, if_false]
      split
      · exact Restr.flat (Flat.unfold_right _ _ _ _)
      cases t <;> (try simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; split <;> restr_auto)
    · intro p hs
      refine ⟨fun pre q => ?_, fun pre q => ?_⟩
      · cases p <;> (try simp at hs) <;> unfold pair_pattern <;> split <;> restr_auto
      · cases p <;> (try simp at hs) <;> unfold binder_pairs <;> split
        all_goals first
          | rfl
          | exact pair_binder_append _ _ _ _
          | (rw [binders_append _ _ _ fun a ha =>
                ih.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)]
             exact pair_binder_append _ _ _ _)
          | exact (ih.2.2 _ (by omega)).2 _ _

/-- A match under the binders `pre ++ rho` is one under `pre`. -/
theorem restr_expr (rho pre : List IdPair) (e f : Expr) :
    Restr rho (pair_expr tys1 tys2 (pre ++ rho) e f) (pair_expr tys1 tys2 pre e f) :=
  (restr_all rho _).1 e (Nat.lt_succ_self _) pre f

theorem restr_type (rho pre : List IdPair) (t u : Ty) :
    Restr rho (pair_type tys1 tys2 (pre ++ rho) t u) (pair_type tys1 tys2 pre t u) :=
  (restr_all rho _).2.1 t (Nat.lt_succ_self _) pre u

/-! ## An expression matches itself -/

/-- Pairs of a variable with itself. -/
def Diag (ps : List IdPair) : Prop := ∀ x y, IdPair.IdPair x y ∈ ps → x = y

/-- A match that pairs variables with themselves. -/
def Refl (a : Option (List IdPair)) : Prop := ∃ ps, a = some ps ∧ Diag ps

theorem Diag.nil : Diag [] := by intro x y h; cases h

theorem Diag.cons {ps : List IdPair} (x : Id) (h : Diag ps) : Diag (.IdPair x x :: ps) := by
  intro a b hm
  rcases List.mem_cons.1 hm with hm | hm
  · cases hm; rfl
  · exact h a b hm

theorem Diag.bind {rho : List IdPair} (h : Diag rho) :
    ∀ ps : List Param, Diag (bind_pairs ps ps rho)
  | [] => by simpa [bind_pairs] using h
  | .Param x _ :: ps => by simp only [bind_pairs]; exact Diag.cons x (Diag.bind h ps)

theorem Diag.seq : ∀ (ps : List Param) {rho : List IdPair}, Diag rho →
    Diag (bind_pairs_seq ps ps rho)
  | [], _, h => by simpa [bind_pairs_seq] using h
  | .Param x _ :: ps, _, h => by simp only [bind_pairs_seq]; exact Diag.seq ps (Diag.cons x h)

theorem Diag.binder {rho : List IdPair} (h : Diag rho) (b : Option Id) :
    Diag (pair_binder b b rho) := by
  cases b with
  | none => simpa [pair_binder] using h
  | some x => simp only [pair_binder]; exact Diag.cons x h

theorem Refl.nil : Refl (some []) := ⟨[], rfl, Diag.nil⟩

theorem Refl.pairs_if {α : Type} (a : α) [Decidable (a = a)] :
    Refl (pairs_if (decide (a = a))) := by
  simp only [decide_true, pairs_if_true]; exact Refl.nil

theorem Refl.join {a b : Option (List IdPair)} (ha : Refl a) (hb : Refl b) :
    Refl (join_pairs a b) := by
  obtain ⟨xs, rfl, hx⟩ := ha
  obtain ⟨ys, rfl, hy⟩ := hb
  refine ⟨xs ++ ys, by simp, ?_⟩
  intro x y hm
  rcases List.mem_append.1 hm with hm | hm
  · exact hx x y hm
  · exact hy x y hm

theorem Refl.var {rho : List IdPair} (h : Diag rho) (x : Id) : Refl (pair_var rho x x) := by
  induction rho with
  | nil =>
    refine ⟨[.IdPair x x], by simp [pair_var], ?_⟩
    intro a b hm; simp at hm; obtain ⟨rfl, rfl⟩ := hm; rfl
  | cons p rho ih =>
    cases p with
    | IdPair a b =>
      have hab : a = b := h a b List.mem_cons_self
      subst hab
      simp only [pair_var]
      split
      · rename_i hx; subst hx; simp only [decide_true, pairs_if_true]; exact Refl.nil
      · exact ih fun a b hm => h a b (List.mem_cons_of_mem _ hm)

theorem refl_exprs : ∀ (es : List Expr) (rho : List IdPair), Diag rho →
    (∀ e ∈ es, ∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho e e)) → Refl (pair_exprs tys1 tys2 rho es es)
  | [], _, _, _ => by simp only [pair_exprs]; exact Refl.nil
  | e :: es, rho, hd, h => by
    simp only [pair_exprs]
    exact Refl.join (h e List.mem_cons_self rho hd)
      (refl_exprs es rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_entries : ∀ (es : List ExprPair) (rho : List IdPair), Diag rho →
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho a a)) ∧ (∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho b b))) →
    Refl (pair_entries tys1 tys2 rho es es)
  | [], _, _, _ => by simp only [pair_entries]; exact Refl.nil
  | .ExprPair a b :: es, rho, hd, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    exact Refl.join (Refl.join (h1.1 rho hd) (h1.2 rho hd))
      (refl_entries es rho hd fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem refl_array_entries : ∀ (es : List ArrayEntry) (rho : List IdPair), Diag rho →
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho e e)) →
    Refl (pair_array_entries tys1 tys2 rho es es)
  | [], _, _, _ => by simp only [pair_array_entries]; exact Refl.nil
  | .ArrayEntry i e :: es, rho, hd, h => by
    simp only [pair_array_entries]
    exact Refl.join ⟨[], by simp [pairs_if], Diag.nil⟩ (Refl.join (h i e List.mem_cons_self rho hd)
      (refl_array_entries es rho hd fun i a ha => h i a (List.mem_cons_of_mem _ ha)))

theorem refl_types : ∀ (ts : List Ty) (rho : List IdPair), Diag rho →
    (∀ t ∈ ts, ∀ rho, Diag rho → Refl (pair_type tys1 tys2 rho t t)) → Refl (pair_types tys1 tys2 rho ts ts)
  | [], _, _, _ => by simp only [pair_types]; exact Refl.nil
  | t :: ts, rho, hd, h => by
    simp only [pair_types]
    exact Refl.join (h t List.mem_cons_self rho hd)
      (refl_types ts rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_params : ∀ (ps : List Param) (rho : List IdPair), Diag rho →
    (∀ x t, Param.Param x t ∈ ps → ∀ rho, Diag rho → Refl (pair_type tys1 tys2 rho t t)) →
    Refl (pair_params tys1 tys2 rho ps ps)
  | [], _, _, _ => by simp only [pair_params]; exact Refl.nil
  | .Param x t :: ps, rho, hd, h => by
    simp only [pair_params]
    exact Refl.join (h x t List.mem_cons_self rho hd)
      (refl_params ps _ (Diag.cons x hd) fun x t ha => h x t (List.mem_cons_of_mem _ ha))

/-- What `refl_all` proves of a pattern: it matches itself, and binds its variables to
themselves. -/
def PatRefl (tys1 tys2 : List TypeBinding) (p : Pattern) : Prop :=
  (∀ rho, Diag rho → Refl (pair_pattern tys1 tys2 rho p p)) ∧
  (∀ rho, Diag rho → Diag (binder_pairs p p rho))

theorem refl_patterns : ∀ (ps : List Pattern) (rho : List IdPair), Diag rho →
    (∀ p ∈ ps, PatRefl tys1 tys2 p) → Refl (pair_patterns tys1 tys2 rho ps ps)
  | [], _, _, _ => by simp only [pair_patterns]; exact Refl.nil
  | p :: ps, rho, hd, h => by
    simp only [pair_patterns]
    exact Refl.join ((h p List.mem_cons_self).1 rho hd)
      (refl_patterns ps rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem diag_binders : ∀ (ps : List Pattern) (rho : List IdPair), Diag rho →
    (∀ p ∈ ps, PatRefl tys1 tys2 p) → Diag (binders_pairs ps ps rho)
  | [], _, hd, _ => by simpa [binders_pairs] using hd
  | p :: ps, rho, hd, h => by
    simp only [binders_pairs]
    exact (h p List.mem_cons_self).2 _
      (diag_binders ps rho hd fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem refl_guard (g : Option Expr) (rho : List IdPair) (hd : Diag rho)
    (h : ∀ e, g = some e → ∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho e e)) :
    Refl (pair_guard tys1 tys2 rho g g) := by
  cases g with
  | none => simp only [pair_guard]; exact Refl.nil
  | some e => simp only [pair_guard]; exact h e rfl rho hd

theorem refl_cases : ∀ (cs : List MatchCase) (rho : List IdPair), Diag rho →
    (∀ p g r, MatchCase.MatchCase p g r ∈ cs → PatRefl tys1 tys2 p ∧
      (∀ e, g = some e → ∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho e e)) ∧
      (∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho r r))) →
    Refl (pair_cases tys1 tys2 rho cs cs)
  | [], _, _, _ => by simp only [pair_cases]; exact Refl.nil
  | .MatchCase p g r :: cs, rho, hd, h => by
    simp only [pair_cases]
    obtain ⟨hp, hg, hr⟩ := h p g r List.mem_cons_self
    have hi := hp.2 rho hd
    exact Refl.join (hp.1 rho hd) (Refl.join (refl_guard g _ hi hg) (Refl.join (hr _ hi)
      (refl_cases cs rho hd fun a b c ha => h a b c (List.mem_cons_of_mem _ ha))))

set_option hygiene false in
/-- One step of `refl_all`: the subterms are smaller than `s`. -/
macro "refl_auto" : tactic => `(tactic| repeat' (first
  | exact Refl.nil
  | exact Refl.pairs_if _
  | (simp only [eq_self, decide_true, pairs_if_true, same_binder_refl, Bool.and_self,
      Bool.and_true, Bool.true_and]; exact Refl.nil)
  | exact Refl.var hd _
  | exact ih.1 _ (by omega) _ hd
  | exact ih.2.1 _ (by omega) _ hd
  | exact ih.2.2.1 _ (by omega) _ hd
  | exact ih.1 _ (by omega) _ (Diag.cons _ hd)
  | exact ih.1 _ (by omega) _ (Diag.bind hd _)
  | exact ih.2.1 _ (by omega) _ (Diag.bind hd _)
  | exact ih.2.1 _ (by omega) _ (Diag.seq _ hd)
  | exact refl_exprs _ _ hd fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact refl_types _ _ hd fun a ha => ih.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega)
  | exact refl_params _ _ hd fun x t ha => ih.2.1 t (by have := param_size ha; omega)
  | exact refl_entries _ _ hd fun a b ha =>
      ⟨ih.1 a (by have := pair_size ha; omega), ih.1 b (by have := pair_size ha; omega)⟩
  | exact refl_array_entries _ _ hd fun i a ha => ih.1 a (by have := entry_size ha; omega)
  | exact refl_patterns _ _ hd fun a ha =>
      ⟨ih.2.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega),
       ih.2.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)⟩
  | exact refl_cases _ _ hd fun p g r ha =>
      ⟨⟨ih.2.2.1 p (by have := case_size ha; omega), ih.2.2.2 p (by have := case_size ha; omega)⟩,
       fun e he => ih.1 e (by have := case_size ha; have := guard_size he; omega),
       ih.1 r (by have := case_size ha; omega)⟩
  | apply Refl.join))

/-- Two type environments where each type parameter matches itself. -/
def TEq (tys1 tys2 : List TypeBinding) : Prop :=
  ∀ x, pair_type tys1 tys2 [] (.TypeParameter x) (.TypeParameter x) = some []

theorem Refl.tp (hT : TEq tys1 tys2) (x : Id) (rho : List IdPair) :
    Refl (pair_type tys1 tys2 rho (.TypeParameter x) (.TypeParameter x)) := by
  rw [pair_type_tp_left _ _ rho [], hT x]; exact Refl.nil

theorem refl_all (hT : TEq tys1 tys2) : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ rho, Diag rho → Refl (pair_expr tys1 tys2 rho e e)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ rho, Diag rho → Refl (pair_type tys1 tys2 rho t t)) ∧
    (∀ p : Pattern, sizeOf p < s → ∀ rho, Diag rho → Refl (pair_pattern tys1 tys2 rho p p)) ∧
    (∀ p : Pattern, sizeOf p < s → ∀ rho, Diag rho → Diag (binder_pairs p p rho)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega, fun p hs => by omega,
      fun p hs => by omega⟩
  | succ s ih =>
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro e hs rho hd
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> refl_auto
    · intro t hs rho hd
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht; exact Refl.tp hT x rho
      rw [pair_type_shape (fun x h => ht ⟨x, h⟩) (not_bound (fun x h => ht ⟨x, h⟩))]
      cases t <;> (try simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; refl_auto)
    · intro p hs rho hd
      cases p <;> (try simp at hs) <;> unfold pair_pattern <;> refl_auto
    · intro p hs rho hd
      cases p <;> (try simp at hs) <;> unfold binder_pairs
      all_goals first
        | exact Diag.binder hd _
        | exact Diag.binder (diag_binders _ _ hd fun a ha =>
            ⟨ih.2.2.1 a (by have := List.sizeOf_lt_of_mem ha; omega),
             ih.2.2.2 a (by have := List.sizeOf_lt_of_mem ha; omega)⟩) _
        | exact ih.2.2.2 _ (by omega) _ hd

/-- An expression matches itself, pairing its free variables with themselves. -/
theorem refl_expr (hT : TEq tys1 tys2) {rho : List IdPair} (hd : Diag rho) (e : Expr) :
    Refl (pair_expr tys1 tys2 rho e e) :=
  (refl_all hT _).1 e (Nat.lt_succ_self _) rho hd

theorem refl_type (hT : TEq tys1 tys2) {rho : List IdPair} (hd : Diag rho) (t : Ty) :
    Refl (pair_type tys1 tys2 rho t t) :=
  (refl_all hT _).2.1 t (Nat.lt_succ_self _) rho hd

theorem forget_forget (p : Option (List IdPair)) : forget_pairs (forget_pairs p) = forget_pairs p := by
  cases p <;> rfl

theorem forget_some {p : Option (List IdPair)} {ps : List IdPair} (h : p = some ps) :
    forget_pairs p = some [] := by
  subst h; rfl

/-- Unfolding a type parameter finds its type. -/
theorem unfold_left_eq (tys2 : List TypeBinding) (x : Id) (u : Ty) : ∀ bs : List TypeBinding,
    pair_unfold_left bs tys2 (.TypeParameter x) u =
      match lookup_type bs x with
      | some (.TypeBinding _ t1 tenv) => closed_pairs (pair_type tenv tys2 [] t1 u)
      | none => none
  | [] => by simp [pair_unfold_left, lookup_type]
  | .TypeBinding y t1 tenv :: rest => by
    simp only [pair_unfold_left, lookup_type, Ty.TypeParameter.injEq]
    by_cases h : x = y
    · subst h; simp
    · rw [dif_neg (Ne.symm h), dif_neg h]; exact unfold_left_eq tys2 x u rest

theorem unfold_right_eq (tys1 : List TypeBinding) (t : Ty) (y : Id) : ∀ bs : List TypeBinding,
    pair_unfold_right tys1 bs t (.TypeParameter y) =
      match lookup_type bs y with
      | some (.TypeBinding _ u1 uenv) => closed_pairs (pair_type tys1 uenv [] t u1)
      | none => none
  | [] => by simp [pair_unfold_right, lookup_type]
  | .TypeBinding z u1 uenv :: rest => by
    simp only [pair_unfold_right, lookup_type, Ty.TypeParameter.injEq]
    by_cases h : y = z
    · subst h; simp
    · rw [dif_neg (Ne.symm h), dif_neg h]; exact unfold_right_eq tys1 t y rest

theorem bound_right_eq (tenv : List TypeBinding) (t : Ty) (y : Id) : ∀ bs : List TypeBinding,
    pair_bound_right tenv t bs (.TypeParameter y) =
      match lookup_type bs y with
      | some (.TypeBinding _ u1 uenv) => forget_pairs (pair_type tenv uenv [] t u1)
      | none => none
  | [] => by simp [pair_bound_right, lookup_type]
  | .TypeBinding z u1 uenv :: rest => by
    simp only [pair_bound_right, lookup_type, Ty.TypeParameter.injEq]
    by_cases h : y = z
    · subst h; simp
    · rw [dif_neg (Ne.symm h), dif_neg h]; exact bound_right_eq tenv t y rest

theorem bound_left_eq (tys2 : List TypeBinding) (x y : Id) : ∀ bs : List TypeBinding,
    pair_bound_left bs tys2 (.TypeParameter x) (.TypeParameter y) =
      match lookup_type bs x with
      | some (.TypeBinding _ t1 tenv) => pair_bound_right tenv t1 tys2 (.TypeParameter y)
      | none => none
  | [] => by simp [pair_bound_left, lookup_type]
  | .TypeBinding z t1 tenv :: rest => by
    simp only [pair_bound_left, lookup_type, Ty.TypeParameter.injEq]
    by_cases h : x = z
    · subst h; simp
    · rw [dif_neg (Ne.symm h), dif_neg h]; exact bound_left_eq tys2 x y rest

/-- The environment of a type that a type parameter is bound to is smaller. -/
theorem lookup_type_size : ∀ {tys : List TypeBinding} {x a : Id} {u : Ty} {uenv : List TypeBinding},
    lookup_type tys x = some (.TypeBinding a u uenv) → sizeOf uenv + 1 < sizeOf tys
  | [], _, _, _, _, h => by simp [lookup_type] at h
  | .TypeBinding y t tenv :: rest, x, a, u, uenv, h => by
    simp only [lookup_type] at h
    split at h
    · simp only [Option.some.injEq, TypeBinding.TypeBinding.injEq] at h
      obtain ⟨-, -, rfl⟩ := h
      simp
      omega
    · have := lookup_type_size h
      simp
      omega

/-- Two bound type parameters match as the types they are bound to do. -/
theorem pair_type_bound {tys1 tys2 : List TypeBinding} (rho : List IdPair) {x y a b : Id} {t u : Ty}
    {tenv uenv : List TypeBinding} (h1 : lookup_type tys1 x = some (.TypeBinding a t tenv))
    (h2 : lookup_type tys2 y = some (.TypeBinding b u uenv)) :
    pair_type tys1 tys2 rho (.TypeParameter x) (.TypeParameter y) =
      forget_pairs (pair_type tenv uenv [] t u) := by
  rw [pair_type_unfold, if_pos (bound_iff.2 ⟨_, _, _, h1⟩), if_pos (bound_iff.2 ⟨_, _, _, h2⟩),
    bound_left_eq, h1]
  dsimp only
  rw [bound_right_eq, h2]

/-- Two type parameters bound in neither environment match when they are the same. -/
theorem pair_type_unbound {tys1 tys2 : List TypeBinding} (rho : List IdPair) {x y : Id}
    (h1 : lookup_type tys1 x = none) (h2 : lookup_type tys2 y = none) :
    pair_type tys1 tys2 rho (.TypeParameter x) (.TypeParameter y) = pairs_if (decide (x = y)) := by
  rw [pair_type_unfold, bound_none h1, bound_none h2]
  simp only [Bool.false_eq_true, if_false]
  exact pair_shape_tp _ _ _ _ _

/-- Each type parameter of an environment matches itself. -/
theorem TEq.self_k : ∀ (n : Nat) (tys : List TypeBinding), sizeOf tys < n → TEq tys tys
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, tys, hn => by
    intro x
    cases hl : lookup_type tys x with
    | none => rw [pair_type_unbound _ hl hl]; simp
    | some bnd =>
      rcases bnd with ⟨b, t1, tenv⟩
      have hsz : sizeOf tenv < n := by
        have := lookup_type_size hl
        omega
      rw [pair_type_bound _ hl hl]
      obtain ⟨ps, hps, -⟩ := refl_type (TEq.self_k n tenv hsz) Diag.nil t1
      exact forget_some hps

theorem TEq.self (tys : List TypeBinding) : TEq tys tys := TEq.self_k _ tys (Nat.lt_succ_self _)

/-- A match under binders is one under none. -/
theorem pair_type_nil {rho : List IdPair} {t u : Ty} {ps : List IdPair}
    (h : pair_type tys1 tys2 rho t u = some ps) : ∃ ps', pair_type tys1 tys2 [] t u = some ps' := by
  have hr := restr_type (tys1 := tys1) (tys2 := tys2) rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨ps', h', -⟩ := hr ps h
  exact ⟨ps', h'⟩

theorem pair_types_nil {rho : List IdPair} {ts us : List Ty} {ps : List IdPair}
    (h : pair_types tys1 tys2 rho ts us = some ps) : ∃ ps', pair_types tys1 tys2 [] ts us = some ps' := by
  have hr := restr_types (tys1 := tys1) (tys2 := tys2) (rho := rho) ts us []
    fun t _ pre u => restr_type rho pre t u
  simp only [List.nil_append] at hr
  obtain ⟨ps', h', -⟩ := hr ps h
  exact ⟨ps', h'⟩

theorem pair_types_cons {rho : List IdPair} {t u : Ty} {ts us : List Ty} {ps : List IdPair}
    (h : pair_types tys1 tys2 rho (t :: ts) (u :: us) = some ps) :
    (∃ p1, pair_type tys1 tys2 rho t u = some p1) ∧ ∃ p2, pair_types tys1 tys2 rho ts us = some p2 := by
  simp only [pair_types] at h
  obtain ⟨xs, ys, h1, h2, -⟩ := join_some h
  exact ⟨⟨xs, h1⟩, ⟨ys, h2⟩⟩

theorem pair_types_length {rho : List IdPair} : ∀ {ts us : List Ty} {ps : List IdPair},
    pair_types tys1 tys2 rho ts us = some ps → ts.length = us.length
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp [pair_types] at h
  | _ :: _, [], _, h => by simp [pair_types] at h
  | _ :: _, _ :: _, _, h => by
    obtain ⟨-, ⟨_, h2⟩⟩ := pair_types_cons h
    simp [pair_types_length h2]

/-- The type parameters that matching type arguments are bound to. -/
theorem lookup_bind2 (x : Id) : ∀ (ids : List Id) (ts us : List Ty) {ps : List IdPair},
    pair_types tys1 tys2 [] ts us = some ps →
    (lookup_type (bind_types ids ts tys1) x = none ∧ lookup_type (bind_types ids us tys2) x = none) ∨
      ∃ a t u ps', lookup_type (bind_types ids ts tys1) x = some (.TypeBinding a t tys1) ∧
        lookup_type (bind_types ids us tys2) x = some (.TypeBinding a u tys2) ∧
        pair_type tys1 tys2 [] t u = some ps'
  | [], _, _, _, _ => Or.inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
  | _ :: _, [], [], _, _ => Or.inl ⟨by simp [bind_types, lookup_type], by simp [bind_types, lookup_type]⟩
  | _ :: _, [], _ :: _, _, h => by simp [pair_types] at h
  | _ :: _, _ :: _, [], _, h => by simp [pair_types] at h
  | y :: ids, t :: ts, u :: us, _, h => by
    obtain ⟨⟨p1, h1⟩, ⟨p2, h2⟩⟩ := pair_types_cons h
    simp only [bind_types, lookup_type]
    by_cases hxy : x = y
    · subst hxy; simp only [dite_true]; exact Or.inr ⟨x, t, u, p1, rfl, rfl, h1⟩
    · simp only [dif_neg hxy]; exact lookup_bind2 x ids ts us h2

/-- Matching type arguments bind type parameters that match themselves. -/
theorem TEq.bind {rho : List IdPair} (ids : List Id) {ts us : List Ty} {ps : List IdPair}
    (h : pair_types tys1 tys2 rho ts us = some ps) :
    TEq (bind_types ids ts tys1) (bind_types ids us tys2) := by
  obtain ⟨ps', h'⟩ := pair_types_nil h
  intro x
  rcases lookup_bind2 x ids ts us h' with ⟨h1, h2⟩ | ⟨a, t, u, p, h1, h2, hp⟩
  · rw [pair_type_unbound _ h1 h2]; simp
  · rw [pair_type_bound _ h1 h2]; exact forget_some hp




/-! ## The pairs of a match are of free variables

The pairs that a match gives are of variables that occur free in the two expressions, and that
its binders don't bind: the environments of closures and propositions keep those variables. -/

/-- No pair of `pre` binds `x` on the left. -/
def NL (pre : List IdPair) (x : Id) : Prop := ∀ a b, IdPair.IdPair a b ∈ pre → x ≠ a

/-- No pair of `pre` binds `y` on the right. -/
def NR (pre : List IdPair) (y : Id) : Prop := ∀ a b, IdPair.IdPair a b ∈ pre → y ≠ b

/-- The pairs of the match `m` under `pre` are of variables that `pre` doesn't bind, and that
satisfy `pe` and `pf`. -/
def Fr (pre : List IdPair) (m : Option (List IdPair)) (pe pf : Id → Prop) : Prop :=
  ∀ xs, m = some xs → ∀ x y, IdPair.IdPair x y ∈ xs → NL pre x ∧ NR pre y ∧ pe x ∧ pf y

section Fr
variable {pre : List IdPair} {pe pf pe' pf' : Id → Prop}

theorem Fr.none : Fr pre none pe pf := by intro xs h; cases h

theorem Fr.nil : Fr pre (some []) pe pf := by intro xs h x y hm; cases h; cases hm

theorem Fr.pairs_if (c : Bool) : Fr pre (pairs_if c) pe pf := by
  intro xs h x y hm
  obtain ⟨rfl, rfl⟩ := pairs_if_some h
  cases hm

theorem Fr.flat {a : Option (List IdPair)} (h : Flat a) : Fr pre a pe pf := by
  rcases h with rfl | rfl
  · exact Fr.none
  · exact Fr.nil

theorem Fr.join {a b : Option (List IdPair)} (ha : Fr pre a pe pf) (hb : Fr pre b pe pf) :
    Fr pre (join_pairs a b) pe pf := by
  intro ps h x y hm
  obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
  rcases List.mem_append.1 hm with hm | hm
  · exact ha _ rfl x y hm
  · exact hb _ rfl x y hm

theorem Fr.mono {m : Option (List IdPair)} (h : Fr pre m pe pf) (he : ∀ x, pe x → pe' x)
    (hf : ∀ y, pf y → pf' y) : Fr pre m pe' pf' := by
  intro xs hx x y hm
  obtain ⟨h1, h2, h3, h4⟩ := h xs hx x y hm
  exact ⟨h1, h2, he x h3, hf y h4⟩

theorem Fr.var (x y : Id) :
    ∀ pre, Fr pre (pair_var pre x y) (fun z => z = x) (fun z => z = y)
  | [] => by
    intro xs h a b hm
    simp only [pair_var, Option.some.injEq] at h
    subst h
    simp only [List.mem_cons, IdPair.IdPair.injEq, List.not_mem_nil, or_false] at hm
    obtain ⟨rfl, rfl⟩ := hm
    refine ⟨?_, ?_, rfl, rfl⟩ <;> intro _ _ h <;> cases h
  | .IdPair a b :: pre => by
    simp only [pair_var]
    split
    · exact Fr.pairs_if _
    · rename_i hx
      split
      · exact Fr.none
      · rename_i hy
        intro xs h x' y' hm
        obtain ⟨h1, h2, rfl, rfl⟩ := Fr.var x y pre xs h x' y' hm
        refine ⟨?_, ?_, rfl, rfl⟩
        · intro c d hc
          rcases List.mem_cons.1 hc with hc | hc
          · cases hc; exact hx
          · exact h1 c d hc
        · intro c d hc
          rcases List.mem_cons.1 hc with hc | hc
          · cases hc; exact hy
          · exact h2 c d hc

/-- Out of one binder. -/
theorem Fr.bind {m : Option (List IdPair)} {a b : Id} (h : Fr (.IdPair a b :: pre) m pe pf) :
    Fr pre m (fun x => x ≠ a ∧ pe x) (fun y => y ≠ b ∧ pf y) := by
  intro xs hx x y hm
  obtain ⟨h1, h2, h3, h4⟩ := h xs hx x y hm
  exact ⟨fun c d hc => h1 c d (List.mem_cons_of_mem _ hc),
    fun c d hc => h2 c d (List.mem_cons_of_mem _ hc),
    ⟨h1 a b List.mem_cons_self, h3⟩, ⟨h2 a b List.mem_cons_self, h4⟩⟩

theorem pair_params_length : ∀ {pre : List IdPair} {ps qs : List Param} {xs : List IdPair},
    pair_params tys1 tys2 pre ps qs = some xs → ps.length = qs.length
  | _, [], [], _, _ => rfl
  | _, [], _ :: _, _, h => by simp [pair_params] at h
  | _, .Param _ _ :: _, [], _, h => by simp [pair_params] at h
  | _, .Param x t :: ps, .Param y u :: qs, _, h => by
    simp only [pair_params] at h
    obtain ⟨_, _, _, h2, _⟩ := join_some h
    simp [pair_params_length h2]

/-- Out of the binders of parameters, all at once. -/
theorem Fr.binds {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Fr (bind_pairs ps qs pre) m pe pf →
      Fr pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.mono (fun x hx => ⟨by simp [param_ids, mem_id], hx⟩)
      (fun y hy => ⟨by simp [param_ids, mem_id], hy⟩)
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs] at h
    refine (Fr.binds ps qs (by simpa using hl) h.bind).mono ?_ ?_
    · rintro x ⟨h1, h2, h3⟩; exact ⟨by simp [param_ids, mem_id, h1, h2], h3⟩
    · rintro y ⟨h1, h2, h3⟩; exact ⟨by simp [param_ids, mem_id, h1, h2], h3⟩

/-- Out of the binders of parameters, one after the other. -/
theorem Fr.binds_seq {m : Option (List IdPair)} :
    ∀ (ps qs : List Param) {pre : List IdPair} {pe pf : Id → Prop}, ps.length = qs.length →
      Fr (bind_pairs_seq ps qs pre) m pe pf →
      Fr pre m (fun x => mem_id x (param_ids ps) = false ∧ pe x)
        (fun y => mem_id y (param_ids qs) = false ∧ pf y)
  | [], [], _, _, _, _, h => h.mono (fun x hx => ⟨by simp [param_ids, mem_id], hx⟩)
      (fun y hy => ⟨by simp [param_ids, mem_id], hy⟩)
  | [], _ :: _, _, _, _, hl, _ => by simp at hl
  | _ :: _, [], _, _, _, hl, _ => by simp at hl
  | .Param a _ :: ps, .Param b _ :: qs, _, _, _, hl, h => by
    simp only [bind_pairs_seq] at h
    refine (Fr.binds_seq ps qs (by simpa using hl) h).bind.mono ?_ ?_
    · rintro x ⟨h1, h2, h3⟩; exact ⟨by simp [param_ids, mem_id, h1, h2], h3⟩
    · rintro y ⟨h1, h2, h3⟩; exact ⟨by simp [param_ids, mem_id, h1, h2], h3⟩

/-- A match of parameters, then of what they bind. -/
theorem Fr.join_params {ps qs : List Param} {m : Option (List IdPair)}
    (ha : Fr pre (pair_params tys1 tys2 pre ps qs) pe pf) (hb : ps.length = qs.length → Fr pre m pe pf) :
    Fr pre (join_pairs (pair_params tys1 tys2 pre ps qs) m) pe pf := by
  intro zs h
  obtain ⟨xs, ys, h1, _, _⟩ := join_some h
  exact Fr.join ha (hb (pair_params_length h1)) zs h

end Fr

theorem fr_exprs : ∀ (es fs : List Expr) (pre : List IdPair),
    (∀ e ∈ es, ∀ pre f, Fr pre (pair_expr tys1 tys2 pre e f) (fun x => occurs_free x e = true)
      (fun y => occurs_free y f = true)) →
    Fr pre (pair_exprs tys1 tys2 pre es fs) (fun x => occurs_free_exprs x es = true)
      (fun y => occurs_free_exprs y fs = true)
  | [], [], _, _ => by simp only [pair_exprs]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_exprs]; exact Fr.none
  | _ :: _, [], _, _ => by simp only [pair_exprs]; exact Fr.none
  | e :: es, f :: fs, pre, h => by
    simp only [pair_exprs]
    refine Fr.join ((h e List.mem_cons_self pre f).mono ?_ ?_)
      ((fr_exprs es fs pre fun a ha => h a (List.mem_cons_of_mem _ ha)).mono ?_ ?_) <;>
    intro z hz <;> simp [occurs_free_exprs, hz]

theorem fr_entries : ∀ (es fs : List ExprPair) (pre : List IdPair),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ pre f, Fr pre (pair_expr tys1 tys2 pre a f) (fun x => occurs_free x a = true)
        (fun y => occurs_free y f = true)) ∧
      (∀ pre f, Fr pre (pair_expr tys1 tys2 pre b f) (fun x => occurs_free x b = true)
        (fun y => occurs_free y f = true))) →
    Fr pre (pair_entries tys1 tys2 pre es fs) (fun x => occurs_free_entries x es = true)
      (fun y => occurs_free_entries y fs = true)
  | [], [], _, _ => by simp only [pair_entries]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_entries]; exact Fr.none
  | .ExprPair _ _ :: _, [], _, _ => by simp only [pair_entries]; exact Fr.none
  | .ExprPair a b :: es, .ExprPair c d :: fs, pre, h => by
    simp only [pair_entries]
    have h1 := h a b List.mem_cons_self
    refine Fr.join (Fr.join ((h1.1 pre c).mono ?_ ?_) ((h1.2 pre d).mono ?_ ?_))
      ((fr_entries es fs pre fun a b ha => h a b (List.mem_cons_of_mem _ ha)).mono ?_ ?_) <;>
    first
      | (intro z hz; simp [occurs_free_entries, hz])
      | (rintro z ⟨h1, h2⟩; simp [occurs_free_entries, h1, h2])

theorem fr_types : ∀ (ts us : List Ty) (pre : List IdPair),
    (∀ t ∈ ts, ∀ pre u, Fr pre (pair_type tys1 tys2 pre t u) (fun x => occurs_free_type x t = true)
      (fun y => occurs_free_type y u = true)) →
    Fr pre (pair_types tys1 tys2 pre ts us) (fun x => occurs_free_types x ts = true)
      (fun y => occurs_free_types y us = true)
  | [], [], _, _ => by simp only [pair_types]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_types]; exact Fr.none
  | _ :: _, [], _, _ => by simp only [pair_types]; exact Fr.none
  | t :: ts, u :: us, pre, h => by
    simp only [pair_types]
    refine Fr.join ((h t List.mem_cons_self pre u).mono ?_ ?_)
      ((fr_types ts us pre fun a ha => h a (List.mem_cons_of_mem _ ha)).mono ?_ ?_) <;>
    first
      | (intro z hz; simp [occurs_free_types, hz])
      | (rintro z ⟨h1, h2⟩; simp [occurs_free_types, h1, h2])

theorem fr_params : ∀ (ps qs : List Param) (pre : List IdPair),
    (∀ x t, Param.Param x t ∈ ps → ∀ pre u, Fr pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) →
    Fr pre (pair_params tys1 tys2 pre ps qs) (fun x => occurs_free_params x ps = true)
      (fun y => occurs_free_params y qs = true)
  | [], [], _, _ => by simp only [pair_params]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_params]; exact Fr.none
  | .Param _ _ :: _, [], _, _ => by simp only [pair_params]; exact Fr.none
  | .Param x t :: ps, .Param y u :: qs, pre, h => by
    simp only [pair_params]
    refine Fr.join ((h x t List.mem_cons_self pre u).mono ?_ ?_)
      ((fr_params ps qs (.IdPair x y :: pre)
        (fun x t ha => h x t (List.mem_cons_of_mem _ ha))).bind.mono ?_ ?_) <;>
    first
      | (intro z hz; simp [occurs_free_params, hz])
      | (rintro z ⟨h1, h2⟩; simp [occurs_free_params, h1, h2])

theorem fr_array_entries : ∀ (es fs : List ArrayEntry) (pre : List IdPair),
    (∀ i a, ArrayEntry.ArrayEntry i a ∈ es → ∀ pre f, Fr pre (pair_expr tys1 tys2 pre a f)
      (fun x => occurs_free x a = true) (fun y => occurs_free y f = true)) →
    Fr pre (pair_array_entries tys1 tys2 pre es fs) (fun x => occurs_free_array_entries x es = true)
      (fun y => occurs_free_array_entries y fs = true)
  | [], [], _, _ => by simp only [pair_array_entries]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_array_entries]; exact Fr.none
  | .ArrayEntry _ _ :: _, [], _, _ => by simp only [pair_array_entries]; exact Fr.none
  | .ArrayEntry i a :: es, .ArrayEntry j b :: fs, pre, h => by
    simp only [pair_array_entries]
    refine Fr.join (Fr.pairs_if _) (Fr.join ((h i a List.mem_cons_self pre b).mono ?_ ?_)
      ((fr_array_entries es fs pre fun i a ha => h i a (List.mem_cons_of_mem _ ha)).mono ?_ ?_)) <;>
    intro z hz <;> simp [occurs_free_array_entries, hz]

/-! ### The binders of matching patterns -/

/-- The identifiers that `ids` adds to its argument are the left ones of `L`. -/
def SplL (ids : List Id → List Id) (L : List IdPair) : Prop :=
  ∀ x acc, mem_id x (ids acc) = true ↔ (mem_id x acc = true ∨ ∃ y, IdPair.IdPair x y ∈ L)

/-- The identifiers that `ids` adds to its argument are the right ones of `L`. -/
def SplR (ids : List Id → List Id) (L : List IdPair) : Prop :=
  ∀ y acc, mem_id y (ids acc) = true ↔ (mem_id y acc = true ∨ ∃ x, IdPair.IdPair x y ∈ L)

theorem SplL.id : SplL (fun acc => acc) [] := fun x acc => by simp
theorem SplR.id : SplR (fun acc => acc) [] := fun y acc => by simp

theorem SplL.comp {f g : List Id → List Id} {L1 L2 : List IdPair} (h1 : SplL f L1) (h2 : SplL g L2) :
    SplL (fun acc => f (g acc)) (L1 ++ L2) := fun x acc => by
  rw [h1, h2]
  constructor
  · rintro ((h | ⟨y, hy⟩) | ⟨y, hy⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y, List.mem_append_right _ hy⟩
    · exact Or.inr ⟨y, List.mem_append_left _ hy⟩
  · rintro (h | ⟨y, hy⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 hy with hy | hy
      · exact Or.inr ⟨y, hy⟩
      · exact Or.inl (Or.inr ⟨y, hy⟩)

theorem SplR.comp {f g : List Id → List Id} {L1 L2 : List IdPair} (h1 : SplR f L1) (h2 : SplR g L2) :
    SplR (fun acc => f (g acc)) (L1 ++ L2) := fun y acc => by
  rw [h1, h2]
  constructor
  · rintro ((h | ⟨x, hx⟩) | ⟨x, hx⟩)
    · exact Or.inl h
    · exact Or.inr ⟨x, List.mem_append_right _ hx⟩
    · exact Or.inr ⟨x, List.mem_append_left _ hx⟩
  · rintro (h | ⟨x, hx⟩)
    · exact Or.inl (Or.inl h)
    · rcases List.mem_append.1 hx with hx | hx
      · exact Or.inr ⟨x, hx⟩
      · exact Or.inl (Or.inr ⟨x, hx⟩)

/-- What a pair of patterns binds: pairs put in front of the outer ones, of their binders. -/
def BSplit (bp : List IdPair → List IdPair) (pi qi : List Id → List Id) : Prop :=
  ∃ L, (∀ rho, bp rho = L ++ rho) ∧ SplL pi L ∧ SplR qi L

theorem BSplit.comp {bp bp' : List IdPair → List IdPair} {pi pi' qi qi' : List Id → List Id}
    (h1 : BSplit bp pi qi) (h2 : BSplit bp' pi' qi') :
    BSplit (fun rho => bp (bp' rho)) (fun acc => pi (pi' acc)) (fun acc => qi (qi' acc)) := by
  obtain ⟨L1, e1, l1, r1⟩ := h1
  obtain ⟨L2, e2, l2, r2⟩ := h2
  exact ⟨L1 ++ L2, fun rho => by simp only [e1, e2, List.append_assoc], l1.comp l2, r1.comp r2⟩

theorem BSplit.id : BSplit (fun rho => rho) (fun acc => acc) (fun acc => acc) :=
  ⟨[], fun _ => rfl, SplL.id, SplR.id⟩

theorem bsplit_binder {b c : Option Id} (h : same_binder b c = true) :
    BSplit (pair_binder b c) (binder_ids b) (binder_ids c) := by
  cases b <;> cases c <;> simp [same_binder] at h
  · exact ⟨[], fun rho => by simp [pair_binder], fun x acc => by simp [binder_ids],
      fun y acc => by simp [binder_ids]⟩
  · rename_i x y
    refine ⟨[.IdPair x y], fun rho => by simp [pair_binder], fun z acc => ?_, fun z acc => ?_⟩ <;>
      simp [binder_ids, mem_id, or_comm]

set_option maxHeartbeats 4000000 in
theorem bsplit_k : ∀ k : Nat,
    (∀ (p q : Pattern) (r : List IdPair) (xs : List IdPair), sizeOf p < k →
      pair_pattern tys1 tys2 r p q = some xs →
      BSplit (binder_pairs p q) (pattern_ids p) (pattern_ids q)) ∧
    (∀ (ps qs : List Pattern) (r : List IdPair) (xs : List IdPair), sizeOf ps < k →
      pair_patterns tys1 tys2 r ps qs = some xs →
      BSplit (binders_pairs ps qs) (patterns_ids ps) (patterns_ids qs))
  | 0 => ⟨fun _ _ _ _ h => absurd h (by omega), fun _ _ _ _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, hps⟩ := bsplit_k k
    refine ⟨fun p q r xs hk h => ?_, fun ps qs r xs hk h => ?_⟩
    · have hfun : ∀ {f g : List IdPair → List IdPair} {a b c d : List Id → List Id},
          f = g → a = b → c = d → BSplit g b d → BSplit f a c := by
        intro f g a b c d h1 h2 h3 h; subst h1 h2 h3; exact h
      cases p <;> cases q <;> simp only [pair_pattern, reduceCtorEq] at h <;>
        simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
          Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
          Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
          Pattern.UnapplyPattern.sizeOf_spec] at hk
      case WildcardPattern.WildcardPattern b c =>
        obtain ⟨hb, -⟩ := pairs_if_some h
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids]) (bsplit_binder hb)
      case ADTPattern.ADTPattern b c subs id2 c2 subs2 =>
        obtain ⟨_, _, h1, h2, -⟩ := join_some h
        obtain ⟨hb, -⟩ := pairs_if_some h1
        simp only [Bool.and_eq_true] at hb
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids])
          ((bsplit_binder hb.1).comp (hps subs subs2 r _ (by omega) h2))
      case TuplePattern.TuplePattern b subs c subs2 =>
        obtain ⟨_, _, h1, h2, -⟩ := join_some h
        obtain ⟨hb, -⟩ := pairs_if_some h1
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids])
          ((bsplit_binder hb).comp (hps subs subs2 r _ (by omega) h2))
      case LiteralPattern.LiteralPattern b lit c lit2 =>
        obtain ⟨_, _, h1, -, -⟩ := join_some h
        obtain ⟨hb, -⟩ := pairs_if_some h1
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids]) (bsplit_binder hb)
      case AlternativePattern.AlternativePattern b subs c subs2 =>
        obtain ⟨_, _, h1, -, -⟩ := join_some h
        obtain ⟨hb, -⟩ := pairs_if_some h1
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids]) (bsplit_binder hb)
      case RefinementPattern.RefinementPattern under x pred under2 x2 pred2 =>
        obtain ⟨_, _, h1, -, -⟩ := join_some h
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids]) (hp under under2 r _ (by omega) h1)
      case UnapplyPattern.UnapplyPattern b recs f tps ie iet g gt subs c recs2 f2 tps2 ie2 iet2 g2 gt2 subs2 =>
        obtain ⟨_, _, h1, h2, -⟩ := join_some h
        obtain ⟨hb, -⟩ := pairs_if_some h1
        obtain ⟨_, _, -, h2, -⟩ := join_some h2
        obtain ⟨_, _, -, h2, -⟩ := join_some h2
        obtain ⟨_, _, -, h2, -⟩ := join_some h2
        obtain ⟨_, _, -, h3, -⟩ := join_some h2
        simp only [Bool.and_eq_true] at hb
        exact hfun (funext fun rho => by simp [binder_pairs]) (funext fun acc => by simp [pattern_ids])
          (funext fun acc => by simp [pattern_ids])
          ((bsplit_binder hb.1).comp (hps subs subs2 r _ (by omega) h3))
    · cases ps with
      | nil =>
        cases qs with
        | nil =>
          exact ⟨[], fun rho => by simp [binders_pairs], fun x acc => by simp [patterns_ids],
            fun y acc => by simp [patterns_ids]⟩
        | cons => simp [pair_patterns] at h
      | cons p rest =>
        cases qs with
        | nil => simp [pair_patterns] at h
        | cons q rest2 =>
          simp only [pair_patterns] at h
          simp only [List.cons.sizeOf_spec] at hk
          obtain ⟨_, _, h1, h2, -⟩ := join_some h
          obtain ⟨L1, e1, l1, r1⟩ := hp p q r _ (by omega) h1
          obtain ⟨L2, e2, l2, r2⟩ := hps rest rest2 r _ (by omega) h2
          exact ⟨L1 ++ L2, fun rho => by simp [binders_pairs, e1, e2],
            fun x acc => by simpa [patterns_ids] using (l1.comp l2) x acc,
            fun y acc => by simpa [patterns_ids] using (r1.comp r2) y acc⟩

/-- Out of the binders of a pattern. -/
theorem Fr.out {L : List IdPair} {pre : List IdPair} {m : Option (List IdPair)} {pe pf : Id → Prop}
    (h : Fr (L ++ pre) m pe pf) :
    Fr pre m (fun x => (¬ ∃ y, IdPair.IdPair x y ∈ L) ∧ pe x)
      (fun y => (¬ ∃ x, IdPair.IdPair x y ∈ L) ∧ pf y) := by
  intro xs hx x y hm
  obtain ⟨h1, h2, h3, h4⟩ := h xs hx x y hm
  exact ⟨fun a b hab => h1 a b (List.mem_append_right _ hab),
    fun a b hab => h2 a b (List.mem_append_right _ hab),
    ⟨fun ⟨b, hb⟩ => h1 x b (List.mem_append_left _ hb) rfl, h3⟩,
    ⟨fun ⟨a, ha⟩ => h2 a y (List.mem_append_left _ ha) rfl, h4⟩⟩

theorem fr_guard {g h : Option Expr} {pre : List IdPair}
    (H : ∀ e, g = some e → ∀ pre f, Fr pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) :
    Fr pre (pair_guard tys1 tys2 pre g h) (fun x => occurs_free_guard x g = true)
      (fun y => occurs_free_guard y h = true) := by
  cases g <;> cases h <;> simp only [pair_guard]
  · exact Fr.nil
  · exact Fr.none
  · exact Fr.none
  · rename_i e f
    exact (H e rfl pre f).mono (fun x hx => by simpa [occurs_free_guard] using hx)
      (fun y hy => by simpa [occurs_free_guard] using hy)

set_option maxHeartbeats 4000000 in
theorem fr_patterns_k (s : Nat) (H : ∀ e : Expr, sizeOf e < s → ∀ pre f, Fr pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true))
    (HT : ∀ t : Ty, sizeOf t < s → ∀ pre u, Fr pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) : ∀ k : Nat,
    (∀ (p q : Pattern) (pre : List IdPair), sizeOf p < k → sizeOf p < s →
      Fr pre (pair_pattern tys1 tys2 pre p q) (fun x => occurs_free_pattern x p = true)
        (fun y => occurs_free_pattern y q = true)) ∧
    (∀ (ps qs : List Pattern) (pre : List IdPair), sizeOf ps < k → sizeOf ps < s →
      Fr pre (pair_patterns tys1 tys2 pre ps qs) (fun x => occurs_free_patterns x ps = true)
        (fun y => occurs_free_patterns y qs = true))
  | 0 => ⟨fun _ _ _ h => absurd h (by omega), fun _ _ _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, hps⟩ := fr_patterns_k s H HT k
    refine ⟨fun p q pre hk hs => ?_, fun ps qs pre hk hs => ?_⟩
    · cases p <;> cases q <;> simp only [pair_pattern, reduceCtorEq] <;>
        simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
          Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
          Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
          Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        first
          | exact Fr.none
          | exact Fr.pairs_if _
          | skip
      case ADTPattern.ADTPattern =>
        exact Fr.join (Fr.pairs_if _) ((hps _ _ pre (by omega) (by omega)).mono
          (fun x hx => by simpa [occurs_free_pattern] using hx)
          (fun y hy => by simpa [occurs_free_pattern] using hy))
      case TuplePattern.TuplePattern =>
        exact Fr.join (Fr.pairs_if _) ((hps _ _ pre (by omega) (by omega)).mono
          (fun x hx => by simpa [occurs_free_pattern] using hx)
          (fun y hy => by simpa [occurs_free_pattern] using hy))
      case AlternativePattern.AlternativePattern =>
        exact Fr.join (Fr.pairs_if _) ((hps _ _ pre (by omega) (by omega)).mono
          (fun x hx => by simpa [occurs_free_pattern] using hx)
          (fun y hy => by simpa [occurs_free_pattern] using hy))
      case LiteralPattern.LiteralPattern =>
        exact Fr.join (Fr.pairs_if _) ((H _ (by omega) pre _).mono
          (fun x hx => by simpa [occurs_free_pattern] using hx)
          (fun y hy => by simpa [occurs_free_pattern] using hy))
      case RefinementPattern.RefinementPattern =>
        exact Fr.join ((hp _ _ pre (by omega) (by omega)).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy]))
          ((H _ (by omega) _ _).bind.mono
            (by rintro z ⟨h1, h2⟩; simp [occurs_free_pattern, h1, h2])
            (by rintro z ⟨h1, h2⟩; simp [occurs_free_pattern, h1, h2]))
      case UnapplyPattern.UnapplyPattern =>
        exact Fr.join (Fr.pairs_if _) (Fr.join 
          ((fr_types _ _ pre fun a ha pre u => HT a (by have := List.sizeOf_lt_of_mem ha; omega) pre u).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy])) (Fr.join 
          ((fr_types _ _ pre fun a ha pre u => HT a (by have := List.sizeOf_lt_of_mem ha; omega) pre u).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy])) (Fr.join 
          ((fr_types _ _ pre fun a ha pre u => HT a (by have := List.sizeOf_lt_of_mem ha; omega) pre u).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy])) (Fr.join
          ((fr_exprs _ _ pre fun a ha pre f => H a (by have := List.sizeOf_lt_of_mem ha; omega) pre f).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy]))
          ((hps _ _ pre (by omega) (by omega)).mono
            (fun x hx => by simp [occurs_free_pattern, hx])
            (fun y hy => by simp [occurs_free_pattern, hy]))))))
    · cases ps with
      | nil => cases qs <;> simp only [pair_patterns] <;> first | exact Fr.nil | exact Fr.none
      | cons p rest =>
        cases qs with
        | nil => simp only [pair_patterns]; exact Fr.none
        | cons q rest2 =>
          simp only [pair_patterns]
          simp only [List.cons.sizeOf_spec] at hk hs
          exact Fr.join ((hp p q pre (by omega) (by omega)).mono
              (fun x hx => by simp [occurs_free_patterns, hx])
              (fun y hy => by simp [occurs_free_patterns, hy]))
            ((hps rest rest2 pre (by omega) (by omega)).mono
              (fun x hx => by simp [occurs_free_patterns, hx])
              (fun y hy => by simp [occurs_free_patterns, hy]))

theorem fr_cases (s : Nat) (H : ∀ e : Expr, sizeOf e < s → ∀ pre f, Fr pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true))
    (HT : ∀ t : Ty, sizeOf t < s → ∀ pre u, Fr pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) :
    ∀ (cs ds : List MatchCase) (pre : List IdPair), sizeOf cs < s →
      Fr pre (pair_cases tys1 tys2 pre cs ds) (fun x => occurs_free_cases x cs = true)
        (fun y => occurs_free_cases y ds = true)
  | [], [], _, _ => by simp only [pair_cases]; exact Fr.nil
  | [], _ :: _, _, _ => by simp only [pair_cases]; exact Fr.none
  | .MatchCase _ _ _ :: _, [], _, _ => by simp only [pair_cases]; exact Fr.none
  | .MatchCase p g r :: cs, .MatchCase q h t :: ds, pre, hs => by
    simp only [pair_cases]
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    intro zs hz
    obtain ⟨xs, ys, h1, h2, rfl⟩ := join_some hz
    obtain ⟨L, eL, lL, rL⟩ := (bsplit_k (sizeOf p + 1)).1 p q pre xs (by omega) h1
    have hpat := (fr_patterns_k s H HT (sizeOf p + 1)).1 p q pre (by omega) (by omega)
    have hg : Fr pre (pair_guard tys1 tys2 (binder_pairs p q pre) g h)
        (fun x => mem_id x (pattern_ids p []) = false ∧ occurs_free_guard x g = true)
        (fun y => mem_id y (pattern_ids q []) = false ∧ occurs_free_guard y h = true) := by
      rw [eL]
      refine (Fr.out (fr_guard fun e he pre f => H e (by subst he; simp at hs; omega) pre f)).mono ?_ ?_
      · rintro x ⟨hn, hx⟩
        refine ⟨?_, hx⟩
        cases hm : mem_id x (pattern_ids p [])
        · rfl
        · rcases (lL x []).1 hm with h | h
          · simp [mem_id] at h
          · exact absurd h hn
      · rintro y ⟨hn, hy⟩
        refine ⟨?_, hy⟩
        cases hm : mem_id y (pattern_ids q [])
        · rfl
        · rcases (rL y []).1 hm with h | h
          · simp [mem_id] at h
          · exact absurd h hn
    have hr : Fr pre (pair_expr tys1 tys2 (binder_pairs p q pre) r t)
        (fun x => mem_id x (pattern_ids p []) = false ∧ occurs_free x r = true)
        (fun y => mem_id y (pattern_ids q []) = false ∧ occurs_free y t = true) := by
      rw [eL]
      refine (Fr.out (H r (by omega) _ t)).mono ?_ ?_
      · rintro x ⟨hn, hx⟩
        refine ⟨?_, hx⟩
        cases hm : mem_id x (pattern_ids p [])
        · rfl
        · rcases (lL x []).1 hm with h | h
          · simp [mem_id] at h
          · exact absurd h hn
      · rintro y ⟨hn, hy⟩
        refine ⟨?_, hy⟩
        cases hm : mem_id y (pattern_ids q [])
        · rfl
        · rcases (rL y []).1 hm with h | h
          · simp [mem_id] at h
          · exact absurd h hn
    have hrest := fr_cases s H HT cs ds pre (by omega)
    refine Fr.join (hpat.mono ?_ ?_) (Fr.join (hg.mono ?_ ?_) (Fr.join (hr.mono ?_ ?_) (hrest.mono ?_ ?_)))
      _ (by rw [h1]; simp [h2]) <;>
    first
      | (intro z hz; simp [occurs_free_cases, hz])
      | (rintro z ⟨h1, h2⟩; simp [occurs_free_cases, h1, h2])

set_option hygiene false in
/-- One step of `fr_all`: the subterms are smaller than `s`. -/
macro "fr_auto" : tactic => `(tactic| repeat' (first
  | exact Fr.none
  | exact Fr.nil
  | exact Fr.pairs_if _
  | exact (Fr.var _ _ _).mono (by intro z h; subst h; simp [occurs_free])
      (by intro z h; subst h; simp [occurs_free])
  | apply Fr.join_params
  | apply Fr.join
  | exact (ih.1 _ (by omega) _ _).mono (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (ih.2 _ (by omega) _ _).mono (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (ih.1 _ (by omega) _ _).bind.mono
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
  | exact fun hl => (Fr.binds _ _ hl (ih.1 _ (by omega) _ _)).mono
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
  | exact fun hl => (Fr.binds _ _ hl (ih.2 _ (by omega) _ _)).mono
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
  | exact fun hl => (Fr.binds_seq _ _ hl (ih.2 _ (by omega) _ _)).mono
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
      (by rintro z ⟨h1, h2⟩; simp [occurs_free, occurs_free_type, h1, h2])
  | exact (fr_exprs _ _ _ fun a ha => ih.1 a (by have := List.sizeOf_lt_of_mem ha; omega)).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (fr_types _ _ _ fun a ha => ih.2 a (by have := List.sizeOf_lt_of_mem ha; omega)).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (fr_params _ _ _ fun x t ha => ih.2 t (by have := param_size ha; omega)).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (fr_entries _ _ _ fun a b ha =>
      ⟨ih.1 a (by have := pair_size ha; omega), ih.1 b (by have := pair_size ha; omega)⟩).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (fr_cases _ ih.1 ih.2 _ _ _ (by omega)).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])
  | exact (fr_array_entries _ _ _ fun i a ha => ih.1 a (by have := entry_size ha; omega)).mono
      (by intro z h; simp [occurs_free, occurs_free_type, h])
      (by intro z h; simp [occurs_free, occurs_free_type, h])))

set_option maxHeartbeats 8000000 in
theorem fr_all : ∀ s : Nat,
    (∀ e : Expr, sizeOf e < s → ∀ pre f, Fr pre (pair_expr tys1 tys2 pre e f)
      (fun x => occurs_free x e = true) (fun y => occurs_free y f = true)) ∧
    (∀ t : Ty, sizeOf t < s → ∀ pre u, Fr pre (pair_type tys1 tys2 pre t u)
      (fun x => occurs_free_type x t = true) (fun y => occurs_free_type y u = true)) := by
  intro s
  induction s with
  | zero => exact ⟨fun e hs => by omega, fun t hs => by omega⟩
  | succ s ih =>
    constructor
    · intro e hs pre f
      cases e <;> (try simp at hs) <;> unfold pair_expr <;> split <;> fr_auto
    · intro t hs pre u
      by_cases ht : ∃ x, t = .TypeParameter x
      · obtain ⟨x, rfl⟩ := ht
        exact Fr.flat (Flat.tp_left _ _ _ _ _)
      have hb1 := not_bound (tys := tys1) (fun x h => ht ⟨x, h⟩)
      rw [pair_type_unfold, hb1]
      simp only [Bool.false_eq_true, if_false]
      split
      · exact Fr.flat (Flat.unfold_right _ _ _ _)
      cases t <;> (try simp at hs) <;>
        first | exact absurd ⟨_, rfl⟩ ht | (unfold pair_shape; split <;> fr_auto)

/-- The pairs of a match are of variables free in the two expressions. -/
theorem fr_expr {e f : Expr} {ps : List IdPair} (h : pair_expr tys1 tys2 [] e f = some ps) {x y : Id}
    (hm : IdPair.IdPair x y ∈ ps) : occurs_free x e = true ∧ occurs_free y f = true := by
  obtain ⟨-, -, h1, h2⟩ := (fr_all _).1 e (Nat.lt_succ_self _) [] f ps h x y hm
  exact ⟨h1, h2⟩

/-- The environment of a closure gives its free variables the values that the whole one does. -/
theorem lookup_trim {x : Id} {e : Expr} (h : occurs_free x e = true) :
    ∀ (seen : List Id), mem_id x seen = false → ∀ vars : List Binding,
      lookup_var (trim_vars e seen vars) x = lookup_var vars x
  | _, _, [] => by simp [trim_vars, lookup_var]
  | seen, hs, .Binding y v :: vars => by
    have ih : x ≠ y → lookup_var (trim_vars e (y :: seen) vars) x = lookup_var vars x :=
      fun hxy => lookup_trim h (y :: seen) (by simp [mem_id, hxy, hs]) vars
    simp only [trim_vars]
    split
    · simp only [lookup_var]; split
      · rfl
      · next hxy => exact ih hxy
    · next hy =>
      simp only [lookup_var]
      split
      · next hxy => subst hxy; exact absurd ⟨h, by simp [hs]⟩ hy
      · next hxy => exact ih hxy

/-! ## The values of paired variables -/

theorem lookup_not_oof (vars : List Binding) (x : Id) : lookup_var vars x ≠ .OutOfFuel := by
  induction vars with
  | nil => simp [lookup_var]
  | cons b vars ih => cases b; simp only [lookup_var]; split <;> simp [ih]

/-- What `equiv_lookup` says of the values of two variables. -/
noncomputable def lk (x y : Id) (r s : Result Value) : Bool :=
  match r, s with
  | .Ok v, .Ok w => equiv_value v w
  | .Stuck, .Stuck => true
  | _, _ => false

theorem unbound_eq (y : Id) (vars : List Binding) :
    unbound y vars = (match lookup_var vars y with | .Stuck => true | _ => false) := by
  induction vars with
  | nil => simp [unbound, lookup_var]
  | cons b vars ih =>
    cases b with
    | Binding z w => by_cases h : y = z <;> simp [unbound, lookup_var, h, ih]

theorem found_eq (v : Value) (y : Id) (vars : List Binding) :
    equiv_found v y vars =
      (match lookup_var vars y with | .Ok w => equiv_value v w | _ => false) := by
  induction vars with
  | nil => unfold equiv_found; simp [lookup_var]
  | cons b vars ih => cases b; unfold equiv_found; simp only [lookup_var]; split <;> simp [*]

theorem lookup_eq (x : Id) (v1 : List Binding) (y : Id) (v2 : List Binding) :
    equiv_lookup x v1 y v2 = lk x y (lookup_var v1 x) (lookup_var v2 y) := by
  induction v1 with
  | nil =>
    unfold equiv_lookup
    simp only [lookup_var, unbound_eq, lk]
    cases lookup_var v2 y <;> simp
  | cons b v1 ih =>
    cases b; unfold equiv_lookup; simp only [lookup_var]
    split
    · simp only [found_eq, lk]; cases lookup_var v2 y <;> simp
    · exact ih

theorem captures_iff (ps : List IdPair) (v1 v2 : List Binding) :
    equiv_captures ps v1 v2 = true ↔
      ∀ x y, IdPair.IdPair x y ∈ ps → equiv_lookup x v1 y v2 = true := by
  induction ps with
  | nil => unfold equiv_captures; simp
  | cons p ps ih =>
    cases p; unfold equiv_captures
    simp only [Bool.and_eq_true, ih, List.mem_cons]
    constructor
    · rintro ⟨h1, h2⟩ x y (h | h)
      · cases h; exact h1
      · exact h2 x y h
    · intro h; exact ⟨h _ _ (Or.inl rfl), fun x y hm => h x y (Or.inr hm)⟩

/-- The environments give equivalent values to the variables that `rho` pairs, and to those it
leaves free that are among `ps`. -/
def Rel (rho ps : List IdPair) (v1 v2 : List Binding) : Prop :=
  ∀ x y qs, pair_var rho x y = some qs → (∀ q ∈ qs, q ∈ ps) → equiv_lookup x v1 y v2 = true

theorem Rel.mono {rho ps ps' : List IdPair} {v1 v2 : List Binding} (h : Rel rho ps v1 v2)
    (hs : ∀ q ∈ ps', q ∈ ps) : Rel rho ps' v1 v2 :=
  fun x y qs hq hm => h x y qs hq fun q hq => hs q (hm q hq)

theorem Rel.left {rho xs ys : List IdPair} {v1 v2 : List Binding} (h : Rel rho (xs ++ ys) v1 v2) :
    Rel rho xs v1 v2 := h.mono fun _ hq => List.mem_append_left _ hq

theorem Rel.right {rho xs ys : List IdPair} {v1 v2 : List Binding} (h : Rel rho (xs ++ ys) v1 v2) :
    Rel rho ys v1 v2 := h.mono fun _ hq => List.mem_append_right _ hq

theorem Rel.cons {rho ps : List IdPair} {v1 v2 : List Binding} (h : Rel rho ps v1 v2)
    (x y : Id) {v w : Value} (hv : equiv_value v w = true) :
    Rel (.IdPair x y :: rho) ps (.Binding x v :: v1) (.Binding y w :: v2) := by
  intro x' y' qs hq hm
  simp only [pair_var] at hq
  rw [lookup_eq]
  simp only [lookup_var]
  split at hq
  · rename_i hx
    obtain ⟨hy, -⟩ := pairs_if_some hq
    simp only [decide_eq_true_eq] at hy
    subst hx; subst hy
    simpa [lk] using hv
  · rename_i hx
    split at hq
    · cases hq
    · rename_i hy
      rw [dite_eq_right_of_eq_false (eq_false hx), dite_eq_right_of_eq_false (eq_false hy),
        ← lookup_eq]
      exact h x' y' qs hq hm

theorem Rel.of_captures {ps : List IdPair} {v1 v2 : List Binding}
    (h : equiv_captures ps v1 v2 = true) : Rel [] ps v1 v2 := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  exact (captures_iff _ _ _).1 h x y (hm _ List.mem_cons_self)

/-- The environments of two closures whose lambdas match under `rho`. -/
theorem Rel.captures {rho ps ps0 : List IdPair} {v1 v2 : List Binding} (h : Rel rho ps v1 v2)
    (hc : Cov rho ps ps0) : equiv_captures ps0 v1 v2 = true := by
  rw [captures_iff]
  intro x y hm
  obtain ⟨qs, h1, h2⟩ := hc x y hm
  exact h x y qs h1 h2

theorem Rel.lookup {rho ps : List IdPair} {v1 v2 : List Binding} (h : Rel rho ps v1 v2)
    {x y : Id} (hq : pair_var rho x y = some ps) :
    equiv_result (lookup_var v1 x) (lookup_var v2 y) = true := by
  have := h x y ps hq fun q hq => hq
  rw [lookup_eq] at this
  have h1 := lookup_not_oof v1 x
  have h2 := lookup_not_oof v2 y
  revert this h1 h2
  cases lookup_var v1 x <;> cases lookup_var v2 y <;> simp [lk, equiv_result]

/-! ## Equivalent values -/

@[simp] theorem values_nil : equiv_values [] [] = true := by unfold equiv_values; rfl
@[simp] theorem values_nil_cons (w : Value) (ws : List Value) :
    equiv_values [] (w :: ws) = false := by
  unfold equiv_values; rfl
@[simp] theorem values_cons_nil (v : Value) (vs : List Value) :
    equiv_values (v :: vs) [] = false := by
  unfold equiv_values; rfl
@[simp] theorem values_cons (v w : Value) (vs ws : List Value) :
    equiv_values (v :: vs) (w :: ws) = (equiv_value v w && equiv_values vs ws) := by
  rw [equiv_values]

@[simp] theorem bag_nil : equiv_bag [] [] = true := by unfold equiv_bag; rfl
@[simp] theorem bag_nil_cons (w : BagEntry) (ws : List BagEntry) :
    equiv_bag [] (w :: ws) = false := by
  unfold equiv_bag; rfl
@[simp] theorem bag_cons_nil (v : BagEntry) (vs : List BagEntry) :
    equiv_bag (v :: vs) [] = false := by
  cases v; unfold equiv_bag; rfl
@[simp] theorem bag_cons (v w : Value) (n m : Int) (vs ws : List BagEntry) :
    equiv_bag (.BagEntry v n :: vs) (.BagEntry w m :: ws) =
      ((decide (n = m) && equiv_value v w) && equiv_bag vs ws) := by
  rw [equiv_bag]

@[simp] theorem map_nil : equiv_map [] [] = true := by unfold equiv_map; rfl
@[simp] theorem map_nil_cons (w : MapEntry) (ws : List MapEntry) :
    equiv_map [] (w :: ws) = false := by
  unfold equiv_map; rfl
@[simp] theorem map_cons_nil (v : MapEntry) (vs : List MapEntry) :
    equiv_map (v :: vs) [] = false := by
  cases v; unfold equiv_map; rfl
@[simp] theorem map_cons (k v l w : Value) (vs ws : List MapEntry) :
    equiv_map (.MapEntry k v :: vs) (.MapEntry l w :: ws) =
      ((equiv_value k l && equiv_value v w) && equiv_map vs ws) := by
  rw [equiv_map]

/-- What the equivalence of `v` and `w` says of `w`, by the shape of `v`. -/
def Inv : Value → Value → Prop
  | .TupleV vs, w => ∃ ws, w = .TupleV ws ∧ equiv_values vs ws = true
  | .ClosureV ps b (.Env tys vars), w => ∃ qs c tys2 vars2 pairs, w = .ClosureV qs c (.Env tys2 vars2) ∧
      join_pairs (pair_params tys tys2 [] ps qs) (pair_expr tys tys2 (bind_pairs ps qs []) b c) =
        some pairs ∧ equiv_captures pairs vars vars2 = true
  | .PropV t (.Env tys vars), w => ∃ u tys2 vars2 pairs, w = .PropV u (.Env tys2 vars2) ∧
      pair_expr tys tys2 [] t u = some pairs ∧ equiv_captures pairs vars vars2 = true
  | .SetV t xs, w => ∃ u ys, w = .SetV u ys ∧ erase t = erase u ∧ equiv_values xs ys = true
  | .BagV t xs, w => ∃ u ys, w = .BagV u ys ∧ erase t = erase u ∧ equiv_bag xs ys = true
  | .MapV k t xs d, w => ∃ k2 t2 ys e, w = .MapV k2 t2 ys e ∧ erase k = erase k2 ∧
      erase t = erase t2 ∧ equiv_map xs ys = true ∧ equiv_value d e = true
  | .ADTV c tps vs, w => ∃ ws, w = .ADTV c tps ws ∧ equiv_values vs ws = true
  | .ArrayV vs, w => ∃ ws, w = .ArrayV ws ∧ equiv_values vs ws = true
  | v, w => w = v

theorem eqv_iff (v w : Value) : equiv_value v w = true ↔ Inv v w := by
  cases v
  case ClosureV ps b env =>
    cases env; unfold equiv_value; simp only [Inv]
    cases w
    case ClosureV qs c env2 =>
      cases env2
      dsimp only
      constructor
      · intro h
        split at h
        · rename_i hj; exact ⟨_, _, _, _, _, rfl, hj, h⟩
        · cases h
      · rintro ⟨qs', c', tys2', vars2', pairs, heq, hj, hc⟩
        cases heq
        rw [hj]; exact hc
    all_goals simp
  case PropV t env =>
    cases env; unfold equiv_value; simp only [Inv]
    cases w
    case PropV u env2 =>
      cases env2
      dsimp only
      constructor
      · intro h
        split at h
        · rename_i hj; exact ⟨_, _, _, _, rfl, hj, h⟩
        · cases h
      · rintro ⟨u', tys2', vars2', pairs, heq, hj, hc⟩
        cases heq
        rw [hj]; exact hc
    all_goals simp
  all_goals unfold equiv_value <;> simp only [Inv]
  all_goals first
    | (simp only [decide_eq_true_eq]; exact eq_comm)
    | (cases w <;>
        simp only [Bool.and_eq_true, decide_eq_true_eq, Value.TupleV.injEq, Value.SetV.injEq,
          Value.BagV.injEq, Value.MapV.injEq, Value.ADTV.injEq, Value.ArrayV.injEq, reduceCtorEq, false_and,
          exists_false, Bool.false_eq_true] <;> (try grind))

/-- Equivalent values contain functions alike. -/
theorem contains_function_eqv_k : ∀ s : Nat,
    (∀ v w, sizeOf v < s → equiv_value v w = true → contains_function v = contains_function w) ∧
    (∀ vs ws, sizeOf vs < s → equiv_values vs ws = true → any_contains_function vs = any_contains_function ws) ∧
    (∀ vs ws, sizeOf vs < s → equiv_bag vs ws = true →
      any_contains_function_bag vs = any_contains_function_bag ws) ∧
    (∀ vs ws, sizeOf vs < s → equiv_map vs ws = true →
      any_contains_function_map vs = any_contains_function_map ws)
  | 0 => ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _),
      fun _ _ h => absurd h (Nat.not_lt_zero _), fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | s + 1 => by
    have ih := contains_function_eqv_k s
    refine ⟨fun v w hs h => ?_, fun vs ws hs h => ?_, fun vs ws hs h => ?_, fun vs ws hs h => ?_⟩
    · have hi := (eqv_iff v w).1 h
      cases v <;> simp only [Inv] at hi
      case TupleV vs =>
        obtain ⟨ws, rfl, hw⟩ := hi
        simp only [contains_function]
        exact ih.2.1 vs ws (by simp at hs; omega) hw
      case ADTV c tps vs =>
        obtain ⟨ws, rfl, hw⟩ := hi
        simp only [contains_function]
        exact ih.2.1 vs ws (by simp at hs; omega) hw
      case ArrayV vs =>
        obtain ⟨ws, rfl, -⟩ := hi
        simp only [contains_function]
      case ClosureV ps b env =>
        cases env; simp only at hi
        obtain ⟨_, _, _, _, _, rfl, -⟩ := hi
        rfl
      case PropV t env =>
        cases env; simp only at hi
        obtain ⟨_, _, _, _, rfl, -⟩ := hi
        rfl
      case SetV =>
        obtain ⟨_, _, rfl, hw⟩ := hi
        simp only [contains_function]
        exact ih.2.1 _ _ (by simp at hs; omega) (by grind)
      case BagV =>
        obtain ⟨_, _, rfl, hw⟩ := hi
        simp only [contains_function]
        exact ih.2.2.1 _ _ (by simp at hs; omega) (by grind)
      case MapV =>
        obtain ⟨_, _, _, _, rfl, hw⟩ := hi
        simp only [contains_function]
        simp only [Value.MapV.sizeOf_spec] at hs
        rw [ih.2.2.2 _ _ (by omega) hw.2.2.1, ih.1 _ _ (by omega) hw.2.2.2]
      all_goals subst hi; rfl
    · cases vs <;> cases ws
      · rfl
      · simp at h
      · simp at h
      · rename_i v vs w ws
        simp only [values_cons, Bool.and_eq_true] at h
        simp only [any_contains_function]
        rw [ih.1 v w (by simp at hs; omega) h.1, ih.2.1 vs ws (by simp at hs; omega) h.2]
    · cases vs <;> cases ws
      · rfl
      · simp at h
      · rename_i v _; cases v; simp at h
      · rename_i v vs w ws
        cases v; cases w
        simp only [bag_cons, Bool.and_eq_true] at h
        simp only [any_contains_function_bag]
        rw [ih.1 _ _ (by simp at hs; omega) h.1.2, ih.2.2.1 vs ws (by simp at hs; omega) h.2]
    · cases vs <;> cases ws
      · rfl
      · simp at h
      · rename_i v _; cases v; simp at h
      · rename_i v vs w ws
        cases v; cases w
        simp only [map_cons, Bool.and_eq_true] at h
        simp only [any_contains_function_map]
        rw [ih.1 _ _ (by simp at hs; omega) h.1.1, ih.1 _ _ (by simp at hs; omega) h.1.2,
          ih.2.2.2 vs ws (by simp at hs; omega) h.2]

theorem contains_function_eqv {v w : Value} (h : equiv_value v w = true) :
    contains_function v = contains_function w :=
  (contains_function_eqv_k _).1 v w (Nat.lt_succ_self _) h

/-! ## A value is equivalent to itself -/

theorem lookup_size {vars : List Binding} {x : Id} {v : Value} (h : lookup_var vars x = .Ok v) :
    sizeOf v < sizeOf vars := by
  induction vars with
  | nil => simp [lookup_var] at h
  | cons b vars ih =>
    cases b
    simp only [lookup_var] at h
    split at h
    · cases h; simp; omega
    · have := ih h; simp; omega

theorem values_refl : ∀ vs : List Value, (∀ v ∈ vs, equiv_value v v = true) →
    equiv_values vs vs = true
  | [], _ => by unfold equiv_values; rfl
  | v :: vs, h => by
    unfold equiv_values
    simp [h v List.mem_cons_self, values_refl vs fun a ha => h a (List.mem_cons_of_mem _ ha)]

theorem bag_refl : ∀ xs : List BagEntry,
    (∀ v n, BagEntry.BagEntry v n ∈ xs → equiv_value v v = true) →
    equiv_bag xs xs = true
  | [], _ => by unfold equiv_bag; rfl
  | .BagEntry v n :: xs, h => by
    unfold equiv_bag
    simp [h v n List.mem_cons_self, bag_refl xs fun a n ha => h a n (List.mem_cons_of_mem _ ha)]

theorem map_refl : ∀ xs : List MapEntry,
    (∀ k v, MapEntry.MapEntry k v ∈ xs → equiv_value k k = true ∧ equiv_value v v = true) →
    equiv_map xs xs = true
  | [], _ => by unfold equiv_map; rfl
  | .MapEntry k v :: xs, h => by
    unfold equiv_map
    simp [h k v List.mem_cons_self, map_refl xs fun a b ha => h a b (List.mem_cons_of_mem _ ha)]

theorem lookup_refl (vars : List Binding) (x : Id)
    (h : ∀ v, lookup_var vars x = .Ok v → equiv_value v v = true) :
    equiv_lookup x vars x vars = true := by
  rw [lookup_eq]
  cases hl : lookup_var vars x
  · simp [lk, h _ hl]
  · simp [lk]
  · exact absurd hl (lookup_not_oof _ _)

theorem eqv_refl_k : ∀ (s : Nat) (v : Value), sizeOf v < s → equiv_value v v = true := by
  intro s
  induction s with
  | zero => intro v hs; omega
  | succ s ih =>
    intro v hs
    cases v
    case ClosureV ps b env =>
      cases env with
      | Env tys vars =>
        unfold equiv_value
        obtain ⟨xs, hx, dx⟩ := refl_params ps [] Diag.nil fun x t _ rho hd =>
          refl_type (TEq.self tys) hd t
        obtain ⟨ys, hy, dy⟩ := refl_expr (TEq.self tys) (Diag.bind Diag.nil ps) b
        simp only [hx, hy, join_some_some, decide_true, Bool.true_and]
        rw [captures_iff]
        intro x y hm
        have hxy : x = y := by
          rcases List.mem_append.1 hm with hm | hm
          · exact dx x y hm
          · exact dy x y hm
        subst hxy
        refine lookup_refl _ _ fun v hl => ih v ?_
        have := lookup_size hl
        simp at hs
        omega
    case PropV t env =>
      cases env with
      | Env tys vars =>
        unfold equiv_value
        obtain ⟨ys, hy, dy⟩ := refl_expr (TEq.self tys) Diag.nil t
        simp only [hy, decide_true, Bool.true_and]
        rw [captures_iff]
        intro x y hm
        have hxy : x = y := dy x y hm
        subst hxy
        refine lookup_refl _ _ fun v hl => ih v ?_
        have := lookup_size hl
        simp at hs
        omega
    case TupleV vs =>
      simp at hs; unfold equiv_value
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case SetV t xs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case ADTV c tps vs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case ArrayV vs =>
      simp at hs; unfold equiv_value
      exact values_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)
    case BagV t xs =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and]
      refine bag_refl _ fun v n hv => ih v ?_
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp at hs; unfold equiv_value
      simp only [decide_true, Bool.true_and, Bool.and_eq_true]
      refine ⟨map_refl _ fun a b hv => ?_, ih d (by omega)⟩
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨ih a (by omega), ih b (by omega)⟩
    all_goals (unfold equiv_value; simp)

/-- A value is equivalent to itself. -/
theorem eqv_refl (v : Value) : equiv_value v v = true := eqv_refl_k _ v (Nat.lt_succ_self _)
theorem eqr_refl (r : Result Value) : equiv_result r r = true := by
  cases r <;> simp [equiv_result, eqv_refl]

theorem values_refl' (vs : List Value) : equiv_values vs vs = true :=
  values_refl vs fun v _ => eqv_refl v

/-! ## Binding parameters -/

theorem values_length : ∀ {vs ws : List Value}, equiv_values vs ws = true → vs.length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: vs, _ :: ws, h => by
    simp only [values_cons, Bool.and_eq_true] at h
    simp [values_length h.2]

theorem params_length : ∀ {ps qs : List Param} {rho pairs : List IdPair},
    pair_params tys1 tys2 rho ps qs = some pairs → (param_ids ps).length = (param_ids qs).length
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [pair_params] at h
  | .Param _ _ :: _, [], _, _, h => by simp [pair_params] at h
  | .Param _ _ :: ps, .Param _ _ :: qs, _, _, h => by
    simp only [pair_params] at h
    obtain ⟨_, _, _, h2, _⟩ := join_some h
    simp [param_ids, params_length h2]

theorem bind_cases : ∀ (ids : List Id) (vs : List Value),
    (∃ bs, bind_all ids vs = .Ok bs ∧ ids.length = vs.length) ∨
    (bind_all ids vs = .Stuck ∧ ids.length ≠ vs.length)
  | [], [] => by simp [bind_all]
  | [], _ :: _ => by simp [bind_all]
  | _ :: _, [] => by simp [bind_all]
  | x :: ids, v :: vs => by
    simp only [bind_all]
    rcases bind_cases ids vs with ⟨bs, h, hl⟩ | ⟨h, hl⟩
    · left; simp [h, hl]
    · right; simp [h, hl]

/-- Equivalent arguments of matching parameters extend related environments. -/
theorem Rel.binds {rho ps : List IdPair} {v1 v2 : List Binding} (h : Rel rho ps v1 v2) :
    ∀ (xs ys : List Param) (vs ws : List Value) (bs bs' : List Binding),
      bind_all (param_ids xs) vs = .Ok bs → bind_all (param_ids ys) ws = .Ok bs' →
      equiv_values vs ws = true →
      Rel (bind_pairs xs ys rho) ps (append_env bs v1) (append_env bs' v2)
  | [], ys, vs, ws, bs, bs', h1, h2, hv => by
    cases vs <;> simp [param_ids, bind_all] at h1
    subst h1
    cases ws <;> simp at hv
    cases ys with
    | nil => simp [param_ids, bind_all] at h2; subst h2; simpa [bind_pairs, append_env] using h
    | cons q ys => cases q; simp [param_ids, bind_all] at h2
  | .Param x t :: xs, ys, vs, ws, bs, bs', h1, h2, hv => by
    cases vs with
    | nil => simp [param_ids, bind_all] at h1
    | cons v vs =>
      cases ws with
      | nil => simp at hv
      | cons w ws =>
        cases ys with
        | nil => simp [param_ids, bind_all] at h2
        | cons q ys =>
          cases q with
          | Param y u =>
            simp only [values_cons, Bool.and_eq_true] at hv
            simp only [param_ids, bind_all] at h1 h2
            split at h1 <;> try cases h1
            split at h2 <;> try cases h2
            rename_i _ bs0 hb0 _ bs0' hb0'
            simp only [bind_pairs, append_env]
            exact (Rel.binds h xs ys vs ws _ _ hb0 hb0' hv.2).cons x y hv.1

/-- Equivalent arguments of the same parameters give environments where every variable has
equivalent values. -/
theorem same_binds : ∀ (ids : List Id) (vs ws : List Value) (bs bs' : List Binding),
    bind_all ids vs = .Ok bs → bind_all ids ws = .Ok bs' → equiv_values vs ws = true →
    ∀ x, equiv_lookup x bs x bs' = true
  | [], vs, ws, bs, bs', h1, h2, hv, x => by
    cases vs <;> simp [bind_all] at h1
    cases ws <;> simp [bind_all] at h2
    subst h1; subst h2
    simp [lookup_eq, lookup_var, lk]
  | y :: ids, vs, ws, bs, bs', h1, h2, hv, x => by
    cases vs with
    | nil => simp [bind_all] at h1
    | cons v vs =>
      cases ws with
      | nil => simp at hv
      | cons w ws =>
        simp only [values_cons, Bool.and_eq_true] at hv
        simp only [bind_all] at h1 h2
        split at h1 <;> try cases h1
        split at h2 <;> try cases h2
        rename_i _ bs0 hb0 _ bs0' hb0'
        have ih := same_binds ids vs ws _ _ hb0 hb0' hv.2 x
        rw [lookup_eq] at ih ⊢
        simp only [lookup_var]
        split
        · simpa [lk] using hv.1
        · exact ih

theorem Rel.same {ps : List IdPair} (hd : Diag ps) {bs bs' : List Binding}
    (h : ∀ x, equiv_lookup x bs x bs' = true) : Rel [] ps bs bs' := by
  intro x y qs hq hm
  simp only [pair_var, Option.some.injEq] at hq
  subst hq
  have := hd x y (hm _ List.mem_cons_self)
  subst this
  exact h x

/-! ## Related results -/

/-- Results that are related values, or the same failure. -/
def RR {α β : Type} (R : α → β → Prop) : Result α → Result β → Prop
  | .Ok a, .Ok b => R a b
  | .Stuck, .Stuck => True
  | .OutOfFuel, .OutOfFuel => True
  | _, _ => False

theorem RR.ok {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β} {a : α}
    (h : RR R r s) (e : r = .Ok a) : ∃ b, s = .Ok b ∧ R a b := by
  subst e; cases s <;> simp only [RR] at h
  exact ⟨_, rfl, h⟩

theorem RR.stuck {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β}
    (h : RR R r s) (e : r = .Stuck) : s = .Stuck := by
  subst e; cases s <;> simp only [RR] at h
  rfl

theorem RR.oof {α β : Type} {R : α → β → Prop} {r : Result α} {s : Result β}
    (h : RR R r s) (e : r = .OutOfFuel) : s = .OutOfFuel := by
  subst e; cases s <;> simp only [RR] at h
  rfl

theorem RR.refl {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (r : Result α) : RR R r r := by
  cases r <;> simp [RR, hR]

/-- Equivalent values, lists of values, entries of bags and entries of maps. -/
abbrev EV (v w : Value) : Prop := equiv_value v w = true
abbrev EVs (vs ws : List Value) : Prop := equiv_values vs ws = true
abbrev EB (xs ys : List BagEntry) : Prop := equiv_bag xs ys = true
abbrev EM (xs ys : List MapEntry) : Prop := equiv_map xs ys = true

theorem RR.refl_ev (r : Result Value) : RR EV r r := RR.refl eqv_refl r

theorem eqr_iff (r s : Result Value) : equiv_result r s = true ↔ RR EV r s := by
  cases r <;> cases s <;> simp [equiv_result, RR]

/-- A step of a proof that two evaluations have related results: the results `r` and `s` that they
match on first are related by `h`. -/
macro "rr_step " h:term " with " b:ident hb:ident : tactic => `(tactic| (
  split <;> rename_i heq
  rotate_left
  · rw [RR.stuck $h heq]; exact trivial
  · rw [RR.oof $h heq]; exact trivial
  have hh := RR.ok $h heq
  obtain ⟨$b:ident, heq2, $hb:ident⟩ := hh
  rw [heq2]
  try dsimp only))

/-- `rr_step`, naming the value of the first result too. -/
macro "rr_step' " h:term " with " a:ident b:ident hb:ident : tactic => `(tactic| (
  split <;> rename_i heq
  rotate_left
  · rw [RR.stuck $h heq]; exact trivial
  · rw [RR.oof $h heq]; exact trivial
  rename_i $a:ident heq1
  have hh := RR.ok $h heq1
  obtain ⟨$b:ident, heq2, $hb:ident⟩ := hh
  rw [heq2]
  try dsimp only))

theorem bag_refl' (xs : List BagEntry) : EB xs xs := bag_refl xs fun v _ _ => eqv_refl v
theorem map_refl' (xs : List MapEntry) : EM xs xs :=
  map_refl xs fun k v _ => ⟨eqv_refl k, eqv_refl v⟩

theorem ev_tuple {vs ws : List Value} (h : EVs vs ws) : EV (.TupleV vs) (.TupleV ws) :=
  (eqv_iff _ _).2 ⟨_, rfl, h⟩
theorem ev_set {t : Ty} {xs ys : List Value} (h : EVs xs ys) : EV (.SetV t xs) (.SetV t ys) :=
  (eqv_iff _ _).2 ⟨_, _, rfl, rfl, h⟩
theorem ev_bag {t : Ty} {xs ys : List BagEntry} (h : EB xs ys) : EV (.BagV t xs) (.BagV t ys) :=
  (eqv_iff _ _).2 ⟨_, _, rfl, rfl, h⟩
theorem ev_map {k t : Ty} {xs ys : List MapEntry} {d e : Value} (h : EM xs ys) (hd : EV d e) :
    EV (.MapV k t xs d) (.MapV k t ys e) :=
  (eqv_iff _ _).2 ⟨_, _, _, _, rfl, rfl, rfl, h, hd⟩
/-- Sets of equivalent elements whose types are the same up to their refinements. -/
theorem ev_set' {t u : Ty} {xs ys : List Value} (hb : erase t = erase u) (h : EVs xs ys) :
    EV (.SetV t xs) (.SetV u ys) :=
  (eqv_iff _ _).2 ⟨_, _, rfl, hb, h⟩
theorem ev_bag' {t u : Ty} {xs ys : List BagEntry} (hb : erase t = erase u) (h : EB xs ys) :
    EV (.BagV t xs) (.BagV u ys) :=
  (eqv_iff _ _).2 ⟨_, _, rfl, hb, h⟩
theorem ev_map' {k t k2 t2 : Ty} {xs ys : List MapEntry} {d e : Value} (hk : erase k = erase k2)
    (ht : erase t = erase t2) (h : EM xs ys) (hd : EV d e) :
    EV (.MapV k t xs d) (.MapV k2 t2 ys e) :=
  (eqv_iff _ _).2 ⟨_, _, _, _, rfl, hk, ht, h, hd⟩
theorem ev_adt {c : Id} {tps : List Ty} {vs ws : List Value} (h : EVs vs ws) :
    EV (.ADTV c tps vs) (.ADTV c tps ws) :=
  (eqv_iff _ _).2 ⟨_, rfl, h⟩
theorem ev_array {vs ws : List Value} (h : EVs vs ws) : EV (.ArrayV vs) (.ArrayV ws) :=
  (eqv_iff _ _).2 ⟨_, rfl, h⟩
theorem ev_prop {t u : Expr} {vars vars2 : List Binding}
    {pairs : List IdPair} (h : pair_expr tys1 tys2 [] t u = some pairs)
    (hc : equiv_captures pairs vars vars2 = true) :
    EV (.PropV t (.Env tys1 vars)) (.PropV u (.Env tys2 vars2)) :=
  (eqv_iff _ _).2 ⟨_, _, _, _, rfl, h, hc⟩

theorem ev_closure {ps qs : List Param} {b c : Expr}
    {vars vars2 : List Binding} {pairs : List IdPair}
    (h : join_pairs (pair_params tys1 tys2 [] ps qs) (pair_expr tys1 tys2 (bind_pairs ps qs []) b c) =
      some pairs)
    (hc : equiv_captures pairs vars vars2 = true) :
    EV (.ClosureV ps b (.Env tys1 vars)) (.ClosureV qs c (.Env tys2 vars2)) :=
  (eqv_iff _ _).2 ⟨_, _, _, _, _, rfl, h, hc⟩

/-- Values that hold no other values. -/
def scalar : Value → Bool
  | .TupleV _ | .ClosureV _ _ _ | .PropV _ _ | .SetV _ _ | .BagV _ _ | .MapV _ _ _ _ | .ADTV _ _ _
  | .ArrayV _ => false
  | _ => true

/-- Equivalent values are the same scalar, or have the same shape and equivalent parts. -/
theorem eqv_elim {motive : Value → Value → Prop} (v w : Value) (h : EV v w)
    (scalar : ∀ v, scalar v = true → motive v v)
    (tuple : ∀ vs ws, EVs vs ws → motive (.TupleV vs) (.TupleV ws))
    (closure : ∀ ps b ta vars qs c tb vars2 pairs,
      join_pairs (pair_params ta tb [] ps qs) (pair_expr ta tb (bind_pairs ps qs []) b c) =
        some pairs →
      equiv_captures pairs vars vars2 = true →
      motive (.ClosureV ps b (.Env ta vars)) (.ClosureV qs c (.Env tb vars2)))
    (set : ∀ t u xs ys, erase t = erase u → EVs xs ys → motive (.SetV t xs) (.SetV u ys))
    (bag : ∀ t u xs ys, erase t = erase u → EB xs ys → motive (.BagV t xs) (.BagV u ys))
    (map : ∀ k t k2 t2 xs ys d e, erase k = erase k2 → erase t = erase t2 → EM xs ys → EV d e →
      motive (.MapV k t xs d) (.MapV k2 t2 ys e))
    (adt : ∀ c tps vs ws, EVs vs ws → motive (.ADTV c tps vs) (.ADTV c tps ws))
    (array : ∀ vs ws, EVs vs ws → motive (.ArrayV vs) (.ArrayV ws))
    (prop : ∀ t ta vars u tb vars2 pairs, pair_expr ta tb [] t u = some pairs →
      equiv_captures pairs vars vars2 = true →
      motive (.PropV t (.Env ta vars)) (.PropV u (.Env tb vars2))) : motive v w := by
  rw [EV, eqv_iff] at h
  cases v
  case PropV t env =>
    cases env
    obtain ⟨u, tb, vars2, pairs, rfl, h1, h2⟩ := h
    exact prop _ _ _ _ _ _ _ h1 h2
  case ClosureV ps b env =>
    cases env
    obtain ⟨qs, c, tb, vars2, pairs, rfl, h1, h2⟩ := h
    exact closure _ _ _ _ _ _ _ _ _ h1 h2
  case TupleV vs => obtain ⟨ws, rfl, h⟩ := h; exact tuple _ _ h
  case SetV t xs => obtain ⟨u, ws, rfl, hb, h⟩ := h; exact set _ _ _ _ hb h
  case BagV t xs => obtain ⟨u, ws, rfl, hb, h⟩ := h; exact bag _ _ _ _ hb h
  case MapV k t xs d =>
    obtain ⟨k2, t2, ys, e, rfl, hk, ht, h1, h2⟩ := h; exact map _ _ _ _ _ _ _ _ hk ht h1 h2
  case ADTV c tps vs => obtain ⟨ws, rfl, h⟩ := h; exact adt _ _ _ _ h
  case ArrayV vs => obtain ⟨ws, rfl, h⟩ := h; exact array _ _ h
  all_goals (simp only [Inv] at h; subst h; exact scalar _ rfl)

theorem eqv_scalar_or {v w : Value} (h : EV v w) :
    v = w ∨ (scalar v = false ∧ scalar w = false) := by
  apply eqv_elim _ _ h <;> intros <;> simp [scalar]

/-- A function that is stuck on the values that hold other values has related results on
equivalent values. -/
theorem strict1 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Result α)
    (hg : ∀ a, scalar a = false → g a = .Stuck) {a a' : Value} (ha : EV a a') :
    RR R (g a) (g a') := by
  rcases eqv_scalar_or ha with rfl | ⟨h1, h2⟩
  · exact RR.refl hR _
  · rw [hg _ h1, hg _ h2]; exact trivial

theorem strict2 {α : Type} {R : α → α → Prop} (hR : ∀ a, R a a) (g : Value → Value → Result α)
    (hl : ∀ a b, scalar a = false → g a b = .Stuck)
    (hr : ∀ a b, scalar b = false → g a b = .Stuck) {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') : RR R (g a b) (g a' b') := by
  rcases eqv_scalar_or ha with rfl | ⟨h1, h2⟩
  · rcases eqv_scalar_or hb with rfl | ⟨h3, h4⟩
    · exact RR.refl hR _
    · rw [hr _ _ h3, hr _ _ h4]; exact trivial
  · rw [hl _ _ h1, hl _ _ h2]; exact trivial

macro "strict_l " g:ident : tactic =>
  `(tactic| (intro a b h; cases a <;> simp [scalar] at h <;> simp [$g:ident]))
macro "strict_r " g:ident : tactic =>
  `(tactic| (intro a b h; cases b <;> simp [scalar] at h <;> cases a <;> simp [$g:ident]))

/-- Two equivalent values are the same, or the goal is about a function that is stuck on values
that hold other values. -/
macro "by_scalar " hw:ident v:ident w:ident : tactic => `(tactic| (
  rcases eqv_scalar_or $hw with hvw | ⟨h1, h2⟩
  rotate_left
  · cases $v:ident <;> simp [scalar] at h1 <;> cases $w:ident <;> simp [scalar] at h2 <;>
      repeat' (first | exact trivial | split)
  subst hvw))

theorem plus_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_plus a b) (arith_plus a' b') :=
  strict2 eqv_refl _ (by strict_l arith_plus) (by strict_r arith_plus) ha hb
theorem minus_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_minus a b) (arith_minus a' b') :=
  strict2 eqv_refl _ (by strict_l arith_minus) (by strict_r arith_minus) ha hb
theorem times_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_times a b) (arith_times a' b') :=
  strict2 eqv_refl _ (by strict_l arith_times) (by strict_r arith_times) ha hb
theorem div_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_div a b) (arith_div a' b') :=
  strict2 eqv_refl _ (by strict_l arith_div) (by strict_r arith_div) ha hb
theorem rem_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_rem a b) (arith_rem a' b') :=
  strict2 eqv_refl _ (by strict_l arith_rem) (by strict_r arith_rem) ha hb
theorem mod_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (arith_mod a b) (arith_mod a' b') :=
  strict2 eqv_refl _ (by strict_l arith_mod) (by strict_r arith_mod) ha hb
theorem lt_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR Eq (arith_lt a b) (arith_lt a' b') :=
  strict2 (fun _ => rfl) _ (by strict_l arith_lt) (by strict_r arith_lt) ha hb
theorem le_rr {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR Eq (arith_le a b) (arith_le a' b') := by
  have := lt_rr hb ha
  unfold arith_le
  revert this
  cases arith_lt b a <;> cases arith_lt b' a' <;> simp [RR]
theorem neg_rr {a a' : Value} (ha : EV a a') : RR EV (arith_neg a) (arith_neg a') :=
  strict1 eqv_refl _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [arith_neg]) ha
theorem bv_binary_rr (op : BitOp) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (bv_binary op a b) (bv_binary op a' b') :=
  strict2 eqv_refl _ (by strict_l bv_binary) (by strict_r bv_binary) ha hb
theorem bv_cast_rr (w : Int) {a a' : Value} (ha : EV a a') : RR EV (bv_cast a w) (bv_cast a' w) :=
  strict1 eqv_refl (fun a => bv_cast a w)
    (by intro a h; cases a <;> simp [scalar] at h <;> simp [bv_cast]) ha
theorem fp_rel_rr (rel : FPRel) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (fp_rel rel a b) (fp_rel rel a' b') :=
  strict2 eqv_refl _ (by strict_l fp_rel) (by strict_r fp_rel) ha hb
theorem fp_binary_rr (op : FPOp) (rm : RoundingMode) {a a' b b' : Value} (ha : EV a a')
    (hb : EV b b') : RR EV (fp_binary op rm a b) (fp_binary op rm a' b') :=
  strict2 eqv_refl _ (by strict_l fp_binary) (by strict_r fp_binary) ha hb
theorem fp_class_rr (k : FPClass) {a a' : Value} (ha : EV a a') :
    RR EV (fp_class k a) (fp_class k a') :=
  strict1 eqv_refl _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [fp_class]) ha
theorem fp_cast_rr (rm : RoundingMode) (e s : Int) {a a' : Value} (ha : EV a a') :
    RR Eq (fp_cast rm e s a) (fp_cast rm e s a') :=
  strict1 (fun _ => rfl) _ (by intro a h; cases a <;> simp [scalar] at h <;> simp [fp_cast]) ha

/-! ## Tuples, constructors, sets, bags and maps -/

theorem nth_rr : ∀ (vs ws : List Value) (i : Int), EVs vs ws → RR EV (nth vs i) (nth ws i)
  | [], [], _, _ => by simp [nth, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | v :: vs, w :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [nth]
    split
    · exact h.1
    · exact nth_rr vs ws _ h.2

theorem select_field_rr (sel : Id) : ∀ (fields : List Param) (vs ws : List Value), EVs vs ws →
    RR EV (select_field fields vs sel) (select_field fields ws sel)
  | [], _, _, _ => by simp [select_field, RR]
  | .Param _ _ :: _, [], [], _ => by simp [select_field, RR]
  | .Param _ _ :: _, [], _ :: _, h => by simp [EVs] at h
  | .Param _ _ :: _, _ :: _, [], h => by simp [EVs] at h
  | .Param f _ :: fs, v :: vs, w :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [select_field]
    split
    · exact h.1
    · exact select_field_rr sel fs vs ws h.2

theorem set_elems_ev {s s' : Value} (h : EV s s') : EVs (set_elems s) (set_elems s') := by
  apply eqv_elim _ _ h <;> intros <;> first
    | exact values_refl' _
    | simp [EVs, set_elems, *]

theorem set_with_ev {s s' : Value} {xs ys : List Value} (h : EV s s') (hx : EVs xs ys) :
    EV (set_with s xs) (set_with s' ys) := by
  apply eqv_elim _ _ h
  case scalar => intro v hv; cases v <;> simp [scalar] at hv <;> simp [EV, set_with, eqv_refl]
  case tuple => intros; exact ev_tuple ‹_›
  case closure => intros; exact ev_closure ‹_› ‹_›
  case prop => intros; exact ev_prop ‹_› ‹_›
  case set => intro _ _ _ _ hb _; exact ev_set' hb hx
  case bag => intro _ _ _ _ hb h; exact ev_bag' hb h
  case map => intro _ _ _ _ _ _ _ _ hk ht h hd; exact ev_map' hk ht h hd
  case adt => intros; exact ev_adt ‹_›
  case array => intros; exact ev_array ‹_›

theorem bag_entries_eb {s s' : Value} (h : EV s s') : EB (bag_entries s) (bag_entries s') := by
  apply eqv_elim _ _ h <;> intros <;> first
    | exact bag_refl' _
    | simp [EB, bag_entries, *]

theorem bag_with_ev {s s' : Value} {xs ys : List BagEntry} (h : EV s s') (hx : EB xs ys) :
    EV (bag_with s xs) (bag_with s' ys) := by
  apply eqv_elim _ _ h
  case scalar => intro v hv; cases v <;> simp [scalar] at hv <;> simp [EV, bag_with, eqv_refl]
  case tuple => intros; exact ev_tuple ‹_›
  case closure => intros; exact ev_closure ‹_› ‹_›
  case prop => intros; exact ev_prop ‹_› ‹_›
  case set => intro _ _ _ _ hb h; exact ev_set' hb h
  case bag => intro _ _ _ _ hb _; exact ev_bag' hb hx
  case map => intro _ _ _ _ _ _ _ _ hk ht h hd; exact ev_map' hk ht h hd
  case adt => intros; exact ev_adt ‹_›
  case array => intros; exact ev_array ‹_›

section
variable {O : Oracle} {P : Program} {fuel : Int} (hR : O.Respects)
include hR

theorem value_eq_eq {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    O.value_eq P fuel a b = O.value_eq P fuel a' b' := by
  have := hR.value_eq P fuel a b a' b'
  simpa [respects_value_eq, show equiv_value a a' = true from ha,
    show equiv_value b b' = true from hb] using this

theorem set_contains_eq {xs ys : List Value} {v w : Value} (hx : EVs xs ys) (hv : EV v w) :
    O.set_contains P fuel xs v = O.set_contains P fuel ys w := by
  have := hR.set_contains P fuel xs v ys w
  simpa [respects_set_contains, show equiv_values xs ys = true from hx,
    show equiv_value v w = true from hv] using this

theorem subset_eq {xs ys xs' ys' : List Value} (hx : EVs xs xs') (hy : EVs ys ys') :
    O.subset P fuel xs ys = O.subset P fuel xs' ys' := by
  have := hR.subset P fuel xs ys xs' ys'
  simpa [respects_subset, show equiv_values xs xs' = true from hx,
    show equiv_values ys ys' = true from hy] using this

theorem bag_get_eq {xs ys : List BagEntry} {v w : Value} (hx : EB xs ys) (hv : EV v w) :
    O.bag_get P fuel xs v = O.bag_get P fuel ys w := by
  have := hR.bag_get P fuel xs v ys w
  simpa [respects_bag_get, show equiv_bag xs ys = true from hx,
    show equiv_value v w = true from hv] using this

theorem map_get_rr {xs ys : List MapEntry} {k l d e : Value} (hx : EM xs ys) (hk : EV k l)
    (hd : EV d e) : RR EV (O.map_get P fuel xs k d) (O.map_get P fuel ys l e) := by
  have := hR.map_get P fuel xs k d ys l e
  rw [← eqr_iff]
  simpa [respects_map_get, show equiv_map xs ys = true from hx,
    show equiv_value k l = true from hk, show equiv_value d e = true from hd] using this

omit hR in
theorem without_functions_ev : ∀ {xs ys : List Value}, EVs xs ys →
    EVs (without_functions xs) (without_functions ys)
  | [], [], _ => by simp [without_functions, EVs]
  | [], _ :: _, h | _ :: _, [], h => by simp [EVs] at h
  | x :: xs, y :: ys, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    have ih := without_functions_ev (xs := xs) (ys := ys) h.2
    rw [without_functions, without_functions, contains_function_eqv h.1]
    split
    · exact ih
    · simp only [EVs, values_cons, Bool.and_eq_true]; exact ⟨h.1, ih⟩

theorem set_insert_rr {xs ys : List Value} {v w : Value} (hx : EVs xs ys) (hv : EV v w) :
    RR EVs (set_insert O P fuel xs v) (set_insert O P fuel ys w) := by
  unfold set_insert
  rw [set_contains_eq hR (without_functions_ev hx) hv, contains_function_eqv hv]
  split
  · simp [RR, EVs, show equiv_values xs ys = true from hx, show equiv_value v w = true from hv]
  split
  · split
    · exact hx
    · simp [RR, EVs, show equiv_values xs ys = true from hx, show equiv_value v w = true from hv]
  · exact trivial
  · exact trivial

theorem set_insert_all_rr : ∀ (vs ws xs ys : List Value), EVs xs ys → EVs vs ws →
    RR EVs (set_insert_all O P fuel xs vs) (set_insert_all O P fuel ys ws)
  | [], [], _, _, hx, _ => by simpa [set_insert_all, RR] using hx
  | [], _ :: _, _, _, _, h => by simp [EVs] at h
  | _ :: _, [], _, _, _, h => by simp [EVs] at h
  | v :: vs, w :: ws, xs, ys, hx, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [set_insert_all]
    rr_step (set_insert_rr hR hx h.1) with zs hz
    exact set_insert_all_rr vs ws _ _ hz h.2

theorem set_filter_rr (keep : Bool) {ys ys' : List Value} (hy : EVs ys ys') :
    ∀ (xs xs' : List Value), EVs xs xs' →
      RR EVs (set_filter O P fuel xs ys keep) (set_filter O P fuel xs' ys' keep)
  | [], [], _ => by simp [set_filter, RR, EVs]
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | x :: xs, x' :: xs', h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [set_filter]
    rw [set_contains_eq hR hy h.1]
    split
    · rr_step (set_filter_rr keep hy xs xs' h.2) with zs hz
      split
      · simp [RR, EVs, show equiv_value x x' = true from h.1, show equiv_values _ zs = true from hz]
      · exact hz
    · exact trivial
    · exact trivial

theorem bag_remove_rr {v w : Value} (hv : EV v w) : ∀ (xs ys : List BagEntry), EB xs ys →
    RR EB (bag_remove O P fuel xs v) (bag_remove O P fuel ys w)
  | [], [], _ => by simp [bag_remove, RR, EB]
  | [], _ :: _, h => by simp [EB] at h
  | _ :: _, [], h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry y m :: ys, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_remove]
    rw [value_eq_eq hR hx hv]
    split
    · split
      · exact bag_remove_rr hv xs ys hr
      · rr_step (bag_remove_rr hv xs ys hr) with zs hz
        simp [RR, EB, hx, show equiv_bag _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem bag_set_rr (n : Int) {xs ys : List BagEntry} {v w : Value} (hx : EB xs ys)
    (hv : EV v w) : RR EB (bag_set O P fuel xs v n) (bag_set O P fuel ys w n) := by
  unfold bag_set
  rr_step (bag_remove_rr hR hv xs ys hx) with zs hz
  split
  · simp [RR, EB, show equiv_value v w = true from hv, show equiv_bag _ zs = true from hz]
  · exact hz

theorem bag_merge_rr (op : BagOp) {ys ys' : List BagEntry} (hy : EB ys ys') :
    ∀ (xs xs' acc acc' : List BagEntry), EB acc acc' → EB xs xs' →
      RR EB (bag_merge O P fuel op acc xs ys) (bag_merge O P fuel op acc' xs' ys')
  | [], [], _, _, ha, _ => by simpa [bag_merge, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EB] at h
  | _ :: _, [], _, _, _, h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry x' m :: xs', acc, acc', ha, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_merge]
    rw [bag_get_eq hR hy hx]
    split
    · rr_step (bag_set_rr hR _ ha hx) with acc2 h2
      exact bag_merge_rr op hy xs xs' _ _ h2 hr
    · exact trivial
    · exact trivial

theorem bag_add_all_rr : ∀ (xs xs' acc acc' : List BagEntry), EB acc acc' → EB xs xs' →
    RR EB (bag_add_all O P fuel acc xs) (bag_add_all O P fuel acc' xs')
  | [], [], _, _, ha, _ => by simpa [bag_add_all, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EB] at h
  | _ :: _, [], _, _, _, h => by simp [EB] at h
  | .BagEntry x n :: xs, .BagEntry x' m :: xs', acc, acc', ha, h => by
    simp only [EB, bag_cons, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, hx⟩, hr⟩ := h
    simp only [bag_add_all]
    rw [bag_get_eq hR ha hx]
    split
    · rr_step (bag_set_rr hR _ ha hx) with acc2 h2
      exact bag_add_all_rr xs xs' _ _ h2 hr
    · exact trivial
    · exact trivial

theorem map_remove_rr {k l : Value} (hk : EV k l) : ∀ (xs ys : List MapEntry), EM xs ys →
    RR EM (map_remove O P fuel xs k) (map_remove O P fuel ys l)
  | [], [], _ => by simp [map_remove, RR, EM]
  | [], _ :: _, h => by simp [EM] at h
  | _ :: _, [], h => by simp [EM] at h
  | .MapEntry x v :: xs, .MapEntry y w :: ys, h => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hv⟩, hr⟩ := h
    simp only [map_remove]
    rw [value_eq_eq hR hx hk]
    split
    · split
      · exact map_remove_rr hk xs ys hr
      · rr_step (map_remove_rr hk xs ys hr) with zs hz
        simp [RR, EM, hx, hv, show equiv_map _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem map_put_rr {xs ys : List MapEntry} {k l v w : Value} (hx : EM xs ys) (hk : EV k l)
    (hv : EV v w) : RR EM (map_put O P fuel xs k v) (map_put O P fuel ys l w) := by
  unfold map_put
  rr_step (map_remove_rr hR hk xs ys hx) with zs hz
  simp [RR, EM, show equiv_value k l = true from hk, show equiv_value v w = true from hv,
    show equiv_map _ zs = true from hz]

theorem map_without_rr {ks ks' : List Value} (hk : EVs ks ks') : ∀ (xs ys : List MapEntry),
    EM xs ys → RR EM (map_without O P fuel xs ks) (map_without O P fuel ys ks')
  | [], [], _ => by simp [map_without, RR, EM]
  | [], _ :: _, h => by simp [EM] at h
  | _ :: _, [], h => by simp [EM] at h
  | .MapEntry x v :: xs, .MapEntry y w :: ys, h => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    obtain ⟨⟨hx, hv⟩, hr⟩ := h
    simp only [map_without]
    rw [set_contains_eq hR hk hx]
    split
    · rr_step (map_without_rr hk xs ys hr) with zs hz
      split
      · exact hz
      · simp [RR, EM, hx, hv, show equiv_map _ zs = true from hz]
    · exact trivial
    · exact trivial

theorem map_take_rr {xs xs' : List MapEntry} {d d' : Value} (hx : EM xs xs') (hd : EV d d') :
    ∀ (ks ks' : List Value) (acc acc' : List MapEntry), EM acc acc' → EVs ks ks' →
      RR EM (map_take O P fuel acc ks xs d) (map_take O P fuel acc' ks' xs' d')
  | [], [], _, _, ha, _ => by simpa [map_take, RR] using ha
  | [], _ :: _, _, _, _, h => by simp [EVs] at h
  | _ :: _, [], _, _, _, h => by simp [EVs] at h
  | k :: ks, k' :: ks', acc, acc', ha, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [map_take]
    rr_step (map_get_rr hR hx h.1 hd) with v' hv
    rr_step (map_put_rr hR ha h.1 hv) with acc2 h2
    exact map_take_rr hx hd ks ks' _ _ h2 h.2

end

/-! ## Arrays and Stainless's other operations -/

theorem values_length_eq : ∀ {vs ws : List Value}, EVs vs ws →
    Semantics.values_length vs = Semantics.values_length ws
  | [], [], _ => rfl
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | _ :: vs, _ :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp [Semantics.values_length, values_length_eq h.2]

theorem array_get_rr : ∀ (vs ws : List Value) (i : Int), EVs vs ws →
    RR EV (array_get vs i) (array_get ws i)
  | [], [], _, _ => by simp [array_get, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | v :: vs, w :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [array_get]
    split
    · exact h.1
    · exact array_get_rr vs ws _ h.2

theorem array_set_rr {v w : Value} (hv : EV v w) : ∀ (vs ws : List Value) (i : Int), EVs vs ws →
    RR EVs (array_set vs i v) (array_set ws i w)
  | [], [], _, _ => by simp [array_set, RR]
  | [], _ :: _, _, h => by simp [EVs] at h
  | _ :: _, [], _, h => by simp [EVs] at h
  | x :: vs, y :: ws, i, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [array_set]
    split
    · simp [RR, EVs, show equiv_value v w = true from hv, show equiv_values vs ws = true from h.2]
    · rr_step (array_set_rr hv vs ws _ h.2) with zs hz
      simp [RR, EVs, show equiv_value x y = true from h.1, show equiv_values _ zs = true from hz]

/-- Equivalent entries of a large array: the same indices, with equivalent values. -/
def EE : List ArrayEntryValue → List ArrayEntryValue → Prop
  | [], [] => True
  | .ArrayEntryValue i v :: es, .ArrayEntryValue j w :: fs => i = j ∧ EV v w ∧ EE es fs
  | _, _ => False

theorem entry_at_ev {d d' : Value} (hd : EV d d') (i : Int) : ∀ (es fs : List ArrayEntryValue),
    EE es fs → EV (entry_at es i d) (entry_at fs i d')
  | [], [], _ => by simpa [entry_at] using hd
  | [], _ :: _, h => by cases h
  | .ArrayEntryValue _ _ :: _, [], h => by cases h
  | .ArrayEntryValue j v :: es, .ArrayEntryValue k w :: fs, h => by
    obtain ⟨rfl, hv, hr⟩ := h
    simp only [entry_at]
    split
    · exact hv
    · exact entry_at_ev hd i es fs hr

theorem array_fill_eq (i n : Int) (d : Value) (es : List ArrayEntryValue) :
    array_fill i n d es = if n ≤ i then [] else entry_at es i d :: array_fill (i + 1) n d es := by
  rw [array_fill]; rfl

theorem array_fill_ev {d d' : Value} (hd : EV d d') {es fs : List ArrayEntryValue} (he : EE es fs)
    (n : Int) : ∀ (k : Nat) (i : Int), (n - i).toNat ≤ k →
      EVs (array_fill i n d es) (array_fill i n d' fs)
  | 0, i, hk => by
    rw [array_fill_eq i n d es, array_fill_eq i n d' fs, if_pos (by omega), if_pos (by omega)]
    simp [EVs]
  | k + 1, i, hk => by
    rw [array_fill_eq i n d es, array_fill_eq i n d' fs]
    by_cases h : n ≤ i
    · rw [if_pos h, if_pos h]; simp [EVs]
    · rw [if_neg h, if_neg h]
      simp only [EVs, values_cons, Bool.and_eq_true]
      exact ⟨entry_at_ev hd i es fs he, array_fill_ev hd he n k (i + 1) (by omega)⟩

theorem int_max_rr : ∀ (vs ws : List Value), EVs vs ws → RR EV (int_max vs) (int_max ws)
  | [], [], _ => by simp [int_max, RR]
  | [], _ :: _, h => by simp [EVs] at h
  | _ :: _, [], h => by simp [EVs] at h
  | v :: vs, w :: ws, h => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    have ih := int_max_rr vs ws h.2
    rcases eqv_scalar_or h.1 with rfl | ⟨h1, h2⟩
    · cases vs <;> cases ws
      · exact RR.refl_ev _
      · simp [EVs] at h
      · simp [EVs] at h
      · cases v <;> simp only [int_max] <;> try exact trivial
        rr_step ih with m hm
        apply eqv_elim _ _ hm <;> intros <;> first | exact RR.refl_ev _ | exact trivial
    · cases v <;> simp [scalar] at h1 <;> cases w <;> simp [scalar] at h2 <;>
        (cases vs <;> cases ws <;> simp [int_max, RR])

theorem jvm_shift_rr (op : BitOp) {a a' b b' : Value} (ha : EV a a') (hb : EV b b') :
    RR EV (jvm_shift op a b) (jvm_shift op a' b') :=
  strict2 eqv_refl _ (by strict_l jvm_shift) (by strict_r jvm_shift) ha hb

theorem zero_divisor_eq {b b' : Value} (h : EV b b') : zero_divisor b = zero_divisor b' := by
  rcases eqv_scalar_or h with rfl | ⟨h1, h2⟩
  · rfl
  · cases b <;> simp [scalar] at h1 <;> cases b' <;> simp [scalar] at h2 <;> rfl

theorem append_env_assoc (bs cs us : List Binding) :
    append_env (append_env bs cs) us = append_env bs (append_env cs us) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp [append_env, ih]

theorem append_values_ev : ∀ {xs ys : List Value} {zs ws : List Value}, EVs xs ys → EVs zs ws →
    EVs (append_values xs zs) (append_values ys ws)
  | [], [], _, _, _, h => by simpa [append_values] using h
  | [], _ :: _, _, _, h, _ => by simp [EVs] at h
  | _ :: _, [], _, _, h, _ => by simp [EVs] at h
  | _ :: _, _ :: _, _, _, h, hz => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [append_values, EVs, values_cons, Bool.and_eq_true]
    exact ⟨h.1, append_values_ev h.2 hz⟩

theorem unapplied_ev {g g' : Value} (h : EV g g') (n : Int) :
    EVs (unapplied g n) (unapplied g' n) := by
  unfold unapplied
  split
  · simp [EVs, show equiv_value g g' = true from h]
  · apply eqv_elim _ _ h <;> intros <;> first | exact values_refl' _ | assumption | simp [EVs]

/-! ## Matches in related environments -/

theorem pair_var_shape {rho : List IdPair} {x y : Id} {qs : List IdPair}
    (h : pair_var rho x y = some qs) : qs = [] ∨ qs = [.IdPair x y] := by
  induction rho with
  | nil => simp only [pair_var, Option.some.injEq] at h; exact Or.inr h.symm
  | cons p rho ih =>
    cases p
    simp only [pair_var] at h
    split at h
    · exact Or.inl (pairs_if_some h).2
    · split at h
      · cases h
      · exact ih h

theorem Rel.append {rho xs ys : List IdPair} {v1 v2 : List Binding} (hx : Rel rho xs v1 v2)
    (hy : Rel rho ys v1 v2) : Rel rho (xs ++ ys) v1 v2 := by
  intro x y qs hq hm
  rcases pair_var_shape hq with rfl | rfl
  · exact hx x y [] hq (by simp)
  · rcases List.mem_append.1 (hm _ List.mem_cons_self) with h | h
    · exact hx x y _ hq (by simpa using h)
    · exact hy x y _ hq (by simpa using h)

/-- The expressions match, and the environments give equivalent values to the variables that the
match pairs. -/
def G (rho : List IdPair) (v1 v2 : List Binding) (a : Option (List IdPair)) : Prop :=
  ∃ xs, a = some xs ∧ Rel rho xs v1 v2

theorem G.not_none {rho : List IdPair} {v1 v2 : List Binding} : ¬ G rho v1 v2 none := by
  rintro ⟨xs, h, -⟩; cases h

theorem G.some {rho : List IdPair} {v1 v2 : List Binding} {a : Option (List IdPair)}
    (h : G rho v1 v2 a) : ∃ xs, a = some xs := by
  obtain ⟨xs, h, -⟩ := h; exact ⟨xs, h⟩

/-- Matching types resolve to the same types without their refinements. -/
theorem resolve_eq {O : Oracle} (hR : O.Respects) {rho : List IdPair} {t u : Ty} {ps : List IdPair}
    (h : pair_type tys1 tys2 rho t u = some ps) :
    erase (O.resolve tys1 t) = erase (O.resolve tys2 u) := by
  obtain ⟨ps', h'⟩ := pair_type_nil h
  have := hR.resolve tys1 t tys2 u
  simp only [respects_resolve, h', decide_eq_true_eq] at this
  exact this

theorem resolve_all_eq {O : Oracle} (hR : O.Respects) {rho : List IdPair} {ts us : List Ty}
    {ps : List IdPair} (h : pair_types tys1 tys2 rho ts us = some ps) :
    erase_all (O.resolve_all tys1 ts) = erase_all (O.resolve_all tys2 us) := by
  obtain ⟨ps', h'⟩ := pair_types_nil h
  have := hR.resolve_all tys1 ts tys2 us
  simp only [respects_resolve_all, h', decide_eq_true_eq] at this
  exact this

theorem G.join_iff {rho : List IdPair} {v1 v2 : List Binding} {a b : Option (List IdPair)} :
    G rho v1 v2 (join_pairs a b) ↔ G rho v1 v2 a ∧ G rho v1 v2 b := by
  constructor
  · rintro ⟨ps, h, hrel⟩
    obtain ⟨xs, ys, rfl, rfl, rfl⟩ := join_some h
    exact ⟨⟨xs, rfl, hrel.left⟩, ⟨ys, rfl, hrel.right⟩⟩
  · rintro ⟨⟨xs, rfl, hx⟩, ⟨ys, rfl, hy⟩⟩
    exact ⟨xs ++ ys, by simp, hx.append hy⟩

theorem G.pairs_if {rho : List IdPair} {v1 v2 : List Binding} {c : Bool} :
    G rho v1 v2 (pairs_if c) ↔ c = true ∧ Rel rho [] v1 v2 := by
  constructor
  · rintro ⟨ps, h, hrel⟩
    obtain ⟨rfl, rfl⟩ := pairs_if_some h
    exact ⟨rfl, hrel⟩
  · rintro ⟨rfl, hrel⟩
    exact ⟨[], by simp, hrel⟩

theorem G.cons {rho : List IdPair} {v1 v2 : List Binding} {a : Option (List IdPair)}
    (h : G rho v1 v2 a) (x y : Id) {v w : Value} (hv : EV v w) :
    G (.IdPair x y :: rho) (.Binding x v :: v1) (.Binding y w :: v2) a := by
  obtain ⟨xs, rfl, hrel⟩ := h
  exact ⟨xs, rfl, hrel.cons x y hv⟩

/-- Trimming the environments to the free variables of two expressions that match keeps the
captures of the match. -/
theorem captures_trim {e f : Expr} {xs : List IdPair} {v1 v2 : List Binding}
    (h : pair_expr tys1 tys2 [] e f = some xs) (hc : equiv_captures xs v1 v2 = true) :
    equiv_captures xs (sort_bindings (trim_vars e [] v1)) (sort_bindings (trim_vars f [] v2)) =
      true := by
  rw [captures_iff] at hc ⊢
  intro x y hm
  obtain ⟨h1, h2⟩ := fr_expr h hm
  rw [lookup_eq, Stainless.Canon.lookup_sort_trim h1, Stainless.Canon.lookup_sort_trim h2, ← lookup_eq]
  exact hc x y hm

/-- Two lambdas that match under `rho` have equivalent closures. -/
theorem closure_ev {rho : List IdPair} {v1 v2 : List Binding} {ps qs : List Param} {b c : Expr}
    (h : G rho v1 v2 (join_pairs (pair_params tys1 tys2 rho ps qs)
      (pair_expr tys1 tys2 (bind_pairs ps qs rho) b c))) :
    EV (.ClosureV ps b (capture (.Env tys1 v1) (.Lambda ps b)))
      (.ClosureV qs c (capture (.Env tys2 v2) (.Lambda qs c))) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho
      (join_pairs (pair_params tys1 tys2 ([] ++ rho) ps qs) (pair_expr tys1 tys2 (bind_pairs ps qs [] ++ rho) b c))
      (join_pairs (pair_params tys1 tys2 [] ps qs) (pair_expr tys1 tys2 (bind_pairs ps qs []) b c)) :=
    Restr.join (restr_params ps qs [] fun x t _ pre u => restr_type rho pre t u)
      (restr_expr rho _ b c)
  rw [← bind_pairs_append] at hr
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  have hm : pair_expr tys1 tys2 [] (.Lambda ps b) (.Lambda qs c) = some xs0 := by unfold pair_expr; exact h0
  simp only [capture]
  exact ev_closure h0 (captures_trim hm (hrel.captures hcov))

/-- The propositions of two terms that match under `rho`. -/
theorem prop_ev {rho : List IdPair} {v1 v2 : List Binding} {t u : Expr}
    (h : G rho v1 v2 (pair_expr tys1 tys2 rho t u)) :
    EV (.PropV t (capture (.Env tys1 v1) t)) (.PropV u (capture (.Env tys2 v2) u)) := by
  obtain ⟨xs, hx, hrel⟩ := h
  have hr : Restr rho (pair_expr tys1 tys2 ([] ++ rho) t u) (pair_expr tys1 tys2 [] t u) := restr_expr rho [] t u
  simp only [List.nil_append] at hr
  obtain ⟨xs0, h0, hcov⟩ := hr xs hx
  simp only [capture]
  exact ev_prop h0 (captures_trim h0 (hrel.captures hcov))

/-! ## Evaluation -/

section
variable {O : Oracle} {P : Program} {gd : Bool} {n : Int}

theorem eqv_bool {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR Eq (eval_bool O P gd n E a) (eval_bool O P gd n E' a') := by
  rw [eval_bool, eval_bool]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_int {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR Eq (eval_int O P gd n E a) (eval_int O P gd n E' a') := by
  rw [eval_int, eval_int]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_rm {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR Eq (eval_rm O P gd n E a) (eval_rm O P gd n E' a') := by
  rw [eval_rm, eval_rm]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_string {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR Eq (eval_string O P gd n E a) (eval_string O P gd n E' a') := by
  rw [eval_string, eval_string]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_set {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR EV (eval_set O P gd n E a) (eval_set O P gd n E' a') := by
  rw [eval_set, eval_set]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl_ev _
    | exact ev_set' ‹_› ‹_›

theorem eqv_bag {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR EV (eval_bag O P gd n E a) (eval_bag O P gd n E' a') := by
  rw [eval_bag, eval_bag]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl_ev _
    | exact ev_bag' ‹_› ‹_›

variable {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding}

theorem eqv_list : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RR EVs (eval_list O P gd n (.Env ta v1) es) (eval_list O P gd n (.Env tb v2) fs)
  | [], [], _, _ => by rw [eval_list, eval_list]; simp [RR, EVs]
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [eval_list, eval_list]
    rr_step (ih e List.mem_cons_self f h.1) with w hw
    rr_step (eqv_list es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2) with ws hws
    simp [RR, EVs, show equiv_value _ w = true from hw, show equiv_values _ ws = true from hws]

theorem eqv_and : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RR EV (eval_and O P gd n (.Env ta v1) es) (eval_and O P gd n (.Env tb v2) fs)
  | [], [], _, _ => by rw [eval_and, eval_and]; exact RR.refl_ev _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [eval_and, eval_and]
    rr_step (eqv_bool (ih e List.mem_cons_self f h.1)) with b' hb
    subst hb
    split
    · exact eqv_and es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2
    · exact RR.refl_ev _

theorem eqv_or : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)) →
    G rho v1 v2 (pair_exprs ta tb rho es fs) →
    RR EV (eval_or O P gd n (.Env ta v1) es) (eval_or O P gd n (.Env tb v2) fs)
  | [], [], _, _ => by rw [eval_or, eval_or]; exact RR.refl_ev _
  | [], _ :: _, _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | _ :: _, [], _, h => by simp only [pair_exprs] at h; exact (G.not_none h).elim
  | e :: es, f :: fs, ih, h => by
    simp only [pair_exprs, G.join_iff] at h
    rw [eval_or, eval_or]
    rr_step (eqv_bool (ih e List.mem_cons_self f h.1)) with b' hb
    subst hb
    split
    · exact RR.refl_ev _
    · exact eqv_or es fs (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h.2

theorem eqv_bag_entries (hR : O.Respects) : ∀ (es fs : List ExprPair) (acc acc' : List BagEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, G rho v1 v2 (pair_expr ta tb rho a f) →
        RR EV (eval O P gd n (.Env ta v1) a) (eval O P gd n (.Env tb v2) f)) ∧
      (∀ f, G rho v1 v2 (pair_expr ta tb rho b f) →
        RR EV (eval O P gd n (.Env ta v1) b) (eval O P gd n (.Env tb v2) f))) →
    G rho v1 v2 (pair_entries ta tb rho es fs) → EB acc acc' →
    RR EB (eval_bag_entries O P gd n (.Env ta v1) acc es)
      (eval_bag_entries O P gd n (.Env tb v2) acc' fs)
  | [], [], _, _, _, _, ha => by rw [eval_bag_entries, eval_bag_entries]; exact ha
  | [], _ :: _, _, _, _, h, _ => by simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair _ _ :: _, [], _, _, _, h, _ => by
    simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair k c :: es, .ExprPair k' c' :: fs, acc, acc', ih, h, ha => by
    simp only [pair_entries, G.join_iff] at h
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := ih k c List.mem_cons_self
    rr_step (h1.1 k' h.1.1) with w hw
    rr_step (eqv_int (h1.2 c' h.1.2)) with m hm
    subst hm
    rr_step (bag_set_rr hR _ ha hw) with acc2 h2
    exact eqv_bag_entries hR es fs _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h.2 h2

theorem eqv_map_entries (hR : O.Respects) : ∀ (es fs : List ExprPair) (acc acc' : List MapEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, G rho v1 v2 (pair_expr ta tb rho a f) →
        RR EV (eval O P gd n (.Env ta v1) a) (eval O P gd n (.Env tb v2) f)) ∧
      (∀ f, G rho v1 v2 (pair_expr ta tb rho b f) →
        RR EV (eval O P gd n (.Env ta v1) b) (eval O P gd n (.Env tb v2) f))) →
    G rho v1 v2 (pair_entries ta tb rho es fs) → EM acc acc' →
    RR EM (eval_map_entries O P gd n (.Env ta v1) acc es)
      (eval_map_entries O P gd n (.Env tb v2) acc' fs)
  | [], [], _, _, _, _, ha => by rw [eval_map_entries, eval_map_entries]; exact ha
  | [], _ :: _, _, _, _, h, _ => by simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair _ _ :: _, [], _, _, _, h, _ => by
    simp only [pair_entries] at h; exact (G.not_none h).elim
  | .ExprPair k c :: es, .ExprPair k' c' :: fs, acc, acc', ih, h, ha => by
    simp only [pair_entries, G.join_iff] at h
    rw [eval_map_entries, eval_map_entries]
    have h1 := ih k c List.mem_cons_self
    rr_step (h1.1 k' h.1.1) with w hw
    rr_step (h1.2 c' h.1.2) with w' hw'
    rr_step (map_put_rr hR ha hw hw') with acc2 h2
    exact eqv_map_entries hR es fs _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) h.2 h2

end

/-! ### Calls and applications, given evaluation with less fuel -/

section
variable {O : Oracle} {P : Program} {gd : Bool} {n : Int}
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd (n - 1) (.Env ta v1) e) (eval O P gd (n - 1) (.Env tb v2) f))
include hpred

theorem apply_rr {f g : Value} {vs ws : List Value} (hf : EV f g) (hv : EVs vs ws) :
    RR EV (apply O P gd n f vs) (apply O P gd n g ws) := by
  apply eqv_elim _ _ hf
  case scalar => intro v hs; cases v <;> simp [scalar] at hs <;> (unfold apply; exact trivial)
  case closure =>
    intro ps b ta vars qs c tb vars2 pairs hj hc
    unfold apply
    split
    · exact trivial
    · rename_i hn
      obtain ⟨xs, ys, hxs, hys, rfl⟩ := join_some hj
      have hlen := params_length hxs
      have hvl := values_length hv
      rcases bind_cases (param_ids ps) vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
        rcases bind_cases (param_ids qs) ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
      · rw [hb, hb']
        exact hpred (by omega) b c _ _ _ ta tb
          ⟨ys, hys, ((Rel.of_captures hc).binds ps qs vs ws bs bs' hb hb' hv).right⟩
      · omega
      · omega
      · rw [hb, hb']; exact trivial
  all_goals (intros; unfold apply; exact trivial)

theorem call_rr (f : Id) {tps1 tps2 : List Ty} {tenv1 tenv2 : List TypeBinding}
    {rho ps0 : List IdPair} (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps0) {vs ws : List Value}
    (hv : EVs vs ws) : RR EV (call O P gd n f tps1 tenv1 vs) (call O P gd n f tps2 tenv2 ws) := by
  unfold call
  split
  · exact trivial
  · rename_i hn
    cases P with
    | Program fs cs ss is eq _ =>
      dsimp only
      split
      · rename_i fd _
        cases fd with
        | FunDef nm tparams params _ _ body =>
          dsimp only
          have hvl := values_length hv
          rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
            rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
          · rw [hb, hb']
            obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.bind tparams ht) Diag.nil body
            exact hpred (by omega) body body [] _ _ _ _
              ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hv)⟩
          · omega
          · omega
          · rw [hb, hb']; exact trivial
      · exact trivial
      · exact trivial

theorem construct_rr (hR : O.Respects) (c : Id) {tps1 tps2 : List Ty} {ta tb : List TypeBinding}
    {rho ps0 : List IdPair} (ht : pair_types ta tb rho tps1 tps2 = some ps0) (v1 v2 : List Binding)
    {vs ws : List Value} (hv : EVs vs ws) :
    RR EV (construct O P gd n (.Env ta v1) c tps1 vs) (construct O P gd n (.Env tb v2) c tps2 ws) := by
  have hres := resolve_all_eq hR ht
  unfold construct
  cases P with
  | Program fs cs ss is eq _ =>
    simp only [env_types, hres]
    split
    · rename_i k _
      cases k with
      | Constructor a s b =>
        dsimp only
        split
        · split
          · exact ev_adt hv
          · rr_step (call_rr hpred _ ht (show EVs [_] [_] by
              simpa [EVs] using ev_adt hv)) with holds hh
            apply eqv_elim _ _ hh
            case scalar => intro v _; split <;> first | exact ev_adt hv | exact trivial
            case prop => intros; exact ev_adt hv
            all_goals (intros; exact trivial)
        · exact trivial
        · exact trivial
    · exact trivial
    · exact trivial

end


/-! ### Pattern matching -/

/-- `Inv`, with the environment of a closure left whole. -/
def Inv' : Value → Value → Prop
  | .ClosureV ps b env, w => ∃ qs c tys2 vars2 pairs, w = .ClosureV qs c (.Env tys2 vars2) ∧
      join_pairs (pair_params (env_types env) tys2 [] ps qs)
        (pair_expr (env_types env) tys2 (bind_pairs ps qs []) b c) = some pairs ∧
      equiv_captures pairs (env_vars env) vars2 = true
  | .PropV t env, w => ∃ u tys2 vars2 pairs, w = .PropV u (.Env tys2 vars2) ∧
      pair_expr (env_types env) tys2 [] t u = some pairs ∧ equiv_captures pairs (env_vars env) vars2 = true
  | v, w => Inv v w

theorem eqv_iff' (v w : Value) : equiv_value v w = true ↔ Inv' v w := by
  rw [eqv_iff]
  cases v
  case ClosureV ps b env => cases env; simp only [Inv, Inv', env_types, env_vars]
  case PropV t env => cases env; simp only [Inv, Inv', env_types, env_vars]
  all_goals rfl

set_option hygiene false in
/-- Cases on the shape of `v`, given its equivalence `h` to `w`, which has the same shape. -/
macro "inv_cases " h:ident v:ident : tactic => `(tactic| (
  have hinv := (eqv_iff' _ _).1 $h
  cases $v:ident
  all_goals simp only [Inv', Inv] at hinv
  all_goals first
    | subst hinv
    | obtain ⟨_, rfl, _⟩ := hinv
    | obtain ⟨_, _, _, _, _, rfl, _, _⟩ := hinv
    | obtain ⟨_, _, _, _, rfl, _, _⟩ := hinv
    | obtain ⟨_, _, _, rfl, _, _⟩ := hinv
    | obtain ⟨_, _, rfl, _, _⟩ := hinv
    | skip))

/-- The bindings that two matches give: none for both, or bindings that extend related
environments to related ones, for the variables that the patterns bind (`bp`). -/
def MR (bp : List IdPair → List IdPair) : Option (List Binding) → Option (List Binding) → Prop
  | none, none => True
  | some bs, some bs' => ∀ rho0 ps u1 u2, Rel rho0 ps u1 u2 →
      Rel (bp rho0) ps (append_env bs u1) (append_env bs' u2)
  | _, _ => False

theorem rel_binder {b c : Option Id} (hs : same_binder b c = true) {v w : Value} (hv : EV v w)
    {rho ps : List IdPair} {u1 u2 bs bs' : List Binding}
    (h : Rel rho ps (append_env bs u1) (append_env bs' u2)) :
    Rel (pair_binder b c rho) ps (append_env (bind_binder b v bs) u1)
      (append_env (bind_binder c w bs') u2) := by
  cases b <;> cases c <;> simp [same_binder] at hs
  · simpa [pair_binder, bind_binder] using h
  · simp only [pair_binder, bind_binder, append_env]; exact h.cons _ _ hv

theorem MR.add {b c : Option Id} (hs : same_binder b c = true) {v w : Value} (hv : EV v w)
    {bp : List IdPair → List IdPair} {m m' : Option (List Binding)} (h : MR bp m m') :
    MR (fun r => pair_binder b c (bp r)) (add_binder b v m) (add_binder c w m') := by
  cases m <;> cases m' <;> simp only [MR, add_binder] at h ⊢
  intro rho0 ps u1 u2 hr
  exact rel_binder hs hv (h rho0 ps u1 u2 hr)

theorem MR.single {b c : Option Id} (hs : same_binder b c = true) {v w : Value} (hv : EV v w) :
    MR (pair_binder b c) (some (bind_binder b v [])) (some (bind_binder c w [])) := by
  intro rho0 ps u1 u2 hr
  exact rel_binder hs hv (by simpa [append_env] using hr)

theorem MR.none' {bp : List IdPair → List IdPair} : MR bp none none := trivial

theorem patterns_length_eq : ∀ {ps qs : List Pattern} {rho : List IdPair} {xs : List IdPair},
    pair_patterns ta tb rho ps qs = some xs → patterns_length ps = patterns_length qs
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp [pair_patterns] at h
  | _ :: _, [], _, _, h => by simp [pair_patterns] at h
  | _ :: _, _ :: _, _, _, h => by
    simp only [pair_patterns] at h
    obtain ⟨_, _, _, h2, _⟩ := join_some h
    simp [patterns_length, patterns_length_eq h2]

section
variable {O : Oracle} {P : Program} {gd : Bool} {n : Int} (hR : O.Respects)
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd (n - 1) (.Env ta v1) e) (eval O P gd (n - 1) (.Env tb v2) f))
  (S : Nat) (ih : ∀ e : Expr, sizeOf e < S → ∀ (f : Expr) (rho : List IdPair)
    (v1 v2 : List Binding) (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f))
include hR hpred ih

/-- What `match_all` proves of a pattern. -/
def MatchP (O : Oracle) (P : Program) (gd : Bool) (n : Int) (p : Pattern) : Prop :=
  ∀ q rho v1 v2 ta tb v w, G rho v1 v2 (pair_pattern ta tb rho p q) → EV v w →
    RR (MR (binder_pairs p q)) (match_pattern O P gd n (.Env ta v1) v p)
      (match_pattern O P gd n (.Env tb v2) w q)

theorem match_patterns_rr : ∀ (ps : List Pattern), (∀ p ∈ ps, MatchP O P gd n p) →
    ∀ qs rho v1 v2 ta tb vs ws, G rho v1 v2 (pair_patterns ta tb rho ps qs) → EVs vs ws →
    RR (MR (binders_pairs ps qs)) (match_patterns O P gd n (.Env ta v1) vs ps)
      (match_patterns O P gd n (.Env tb v2) ws qs)
  | [], _, [], _, _, _, _, _, [], [], _, _ => by
    rw [match_patterns, match_patterns]
    simp only [RR, MR]; intro rho0 ps u1 u2 hr; simpa [binders_pairs, append_env] using hr
  | [], _, [], _, _, _, _, _, [], _ :: _, _, hv => by simp [EVs] at hv
  | [], _, [], _, _, _, _, _, _ :: _, [], _, hv => by simp [EVs] at hv
  | [], _, [], _, _, _, _, _, _ :: _, _ :: _, _, _ => by
    unfold match_patterns; exact trivial
  | [], _, _ :: _, _, _, _, _, _, _, _, h, _ => by simp only [pair_patterns] at h; exact (G.not_none h).elim
  | _ :: _, _, [], _, _, _, _, _, _, _, h, _ => by simp only [pair_patterns] at h; exact (G.not_none h).elim
  | p :: ps, hp, q :: qs, rho, v1, v2, ta, tb, vs, ws, h, hv => by
    simp only [pair_patterns, G.join_iff] at h
    cases vs <;> cases ws <;> simp [EVs] at hv
    · rw [match_patterns, match_patterns]; exact trivial
    · rename_i v vs w ws
      rw [match_patterns, match_patterns]
      try dsimp only
      rr_step' (hp p List.mem_cons_self q rho v1 v2 ta tb v w h.1 hv.1) with m m' hm
      cases m <;> cases m' <;> simp only [MR] at hm
      · exact trivial
      · rename_i bs bs'
        dsimp only
        rr_step' (match_patterns_rr ps (fun a ha => hp a (List.mem_cons_of_mem _ ha)) qs rho v1 v2
          ta tb vs ws h.2 hv.2) with k k' hk
        cases k <;> cases k' <;> simp only [MR] at hk
        · exact trivial
        · rename_i cs cs'
          simp only [RR, MR]
          intro rho0 ps0 u1 u2 hr
          rw [append_env_assoc, append_env_assoc]
          simp only [binders_pairs]
          exact hm _ _ _ _ (hk rho0 ps0 u1 u2 hr)

theorem match_any_rr : ∀ (ps : List Pattern), (∀ p ∈ ps, MatchP O P gd n p) →
    ∀ qs rho v1 v2 ta tb v w, G rho v1 v2 (pair_patterns ta tb rho ps qs) → EV v w →
    RR Eq (match_any O P gd n (.Env ta v1) v ps) (match_any O P gd n (.Env tb v2) w qs)
  | [], _, [], _, _, _, _, _, _, _, _, _ => by rw [match_any, match_any]; exact rfl
  | [], _, _ :: _, _, _, _, _, _, _, _, h, _ => by simp only [pair_patterns] at h; exact (G.not_none h).elim
  | _ :: _, _, [], _, _, _, _, _, _, _, h, _ => by simp only [pair_patterns] at h; exact (G.not_none h).elim
  | p :: ps, hp, q :: qs, rho, v1, v2, ta, tb, v, w, h, hv => by
    simp only [pair_patterns, G.join_iff] at h
    rw [match_any, match_any]
    rr_step' (hp p List.mem_cons_self q rho v1 v2 ta tb v w h.1 hv) with m m' hm
    cases m <;> cases m' <;> simp only [MR] at hm
    · exact match_any_rr ps (fun a ha => hp a (List.mem_cons_of_mem _ ha)) qs rho v1 v2 ta tb v w
        h.2 hv
    · exact rfl

theorem match_all : ∀ (k : Nat) (p : Pattern), sizeOf p < k → sizeOf p < S → MatchP O P gd n p
  | 0, _, hk, _ => absurd hk (by omega)
  | k + 1, p, hk, hS => by
    have hsub : ∀ ps : List Pattern, sizeOf ps < sizeOf p → ∀ a ∈ ps, MatchP O P gd n a :=
      fun ps hps a ha => match_all k a (by have := List.sizeOf_lt_of_mem ha; omega)
        (by have := List.sizeOf_lt_of_mem ha; omega)
    intro q rho v1 v2 ta tb v w h hv
    cases p with
    | WildcardPattern b =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c
      obtain ⟨hs, -⟩ := G.pairs_if.1 h
      unfold match_pattern
      simp only [binder_pairs]
      exact MR.single hs hv
    | ADTPattern b c1 subs =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c c2 subs2
      simp only [G.join_iff, G.pairs_if, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hs, rfl⟩, -⟩, hsubs⟩ := h
      unfold match_pattern
      have hb : binder_pairs (.ADTPattern b c1 subs) (.ADTPattern c c1 subs2) =
          fun r => pair_binder b c (binders_pairs subs subs2 r) := by
        funext r; simp [binder_pairs]
      rw [hb]
      inv_cases hv v
      case ADTV d tps vs ws hvs =>
        try dsimp only
        split
        · rr_step' (match_patterns_rr hR hpred S ih subs (hsub subs (by simp; omega)) subs2 rho v1 v2
            ta tb vs ws hsubs hvs) with m m' hm
          exact MR.add hs (ev_adt hvs) hm
        · exact trivial
      all_goals exact trivial
    | TuplePattern b subs =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c subs2
      simp only [G.join_iff, G.pairs_if] at h
      obtain ⟨⟨hs, -⟩, hsubs⟩ := h
      unfold match_pattern
      have hb : binder_pairs (.TuplePattern b subs) (.TuplePattern c subs2) =
          fun r => pair_binder b c (binders_pairs subs subs2 r) := by
        funext r; simp [binder_pairs]
      rw [hb]
      inv_cases hv v
      case TupleV vs ws hvs =>
        try dsimp only
        rr_step' (match_patterns_rr hR hpred S ih subs (hsub subs (by simp; omega)) subs2 rho v1 v2
          ta tb vs ws hsubs hvs) with m m' hm
        exact MR.add hs (ev_tuple hvs) hm
      all_goals exact trivial
    | LiteralPattern b lit =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c lit2
      simp only [G.join_iff, G.pairs_if] at h
      obtain ⟨⟨hs, -⟩, hlit⟩ := h
      unfold match_pattern
      simp only [binder_pairs]
      simp at hk hS
      rr_step (ih lit (by omega) lit2 rho v1 v2 ta tb hlit) with l' hl
      rw [value_eq_eq hR hv hl]
      split
      · split
        · exact MR.single hs hv
        · exact trivial
      · exact trivial
      · exact trivial
    | AlternativePattern b subs =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c subs2
      simp only [G.join_iff, G.pairs_if] at h
      obtain ⟨⟨hs, -⟩, hsubs⟩ := h
      unfold match_pattern
      simp only [binder_pairs]
      rr_step (match_any_rr hR hpred S ih subs (hsub subs (by simp; omega)) subs2 rho v1 v2 ta tb v w
        hsubs hv) with a' ha
      subst ha
      split
      · exact MR.single hs hv
      · exact trivial
    | RefinementPattern under x pred =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i under2 x2 pred2
      simp only [G.join_iff] at h
      obtain ⟨hu, hp⟩ := h
      unfold match_pattern
      simp only [binder_pairs]
      simp at hk hS
      rr_step' (match_all k under (by omega) (by omega) under2 rho v1 v2 ta tb v w hu hv) with m m' hm
      cases m <;> cases m' <;> simp only [MR] at hm
      · exact trivial
      · try dsimp only
        simp only [env_bind]
        rr_step (eqv_bool (ih pred (by omega) pred2 _ _ _ ta tb (G.cons hp x x2 hv))) with b' hb'
        subst hb'
        split
        · exact hm
        · exact trivial
    | UnapplyPattern b recs f tps ie iet get gett subs =>
      unfold pair_pattern at h; split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i c recs2 f2 tps2 ie2 iet2 get2 gett2 subs2
      simp only [G.join_iff, G.pairs_if, Bool.and_eq_true, decide_eq_true_eq] at h
      obtain ⟨⟨⟨hs, rfl, rfl, rfl⟩, -⟩, htp, hiet, hgett, hrecs, hsubs⟩ := h
      obtain ⟨_, htp⟩ := G.some htp
      obtain ⟨_, hiet⟩ := G.some hiet
      obtain ⟨_, hgett⟩ := G.some hgett
      unfold match_pattern
      have hb : binder_pairs (.UnapplyPattern b recs f tps ie iet get gett subs)
          (.UnapplyPattern c recs2 f tps2 ie iet2 get gett2 subs2) =
          fun r => pair_binder b c (binders_pairs subs subs2 r) := by
        funext r; simp [binder_pairs]
      rw [hb]
      simp at hk hS
      simp only [env_types]
      rr_step (eqv_list recs recs2 (fun a ha f hG =>
        ih a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG) hrecs) with rs hrs
      rr_step' (call_rr hpred f htp (append_values_ev hrs (show EVs [v] [w] by
        simp [EVs, show equiv_value v w = true from hv]))) with u0 u hu
      rr_step' (call_rr hpred ie hiet (show EVs [u0] [u] by
        simp [EVs, show equiv_value u0 u = true from hu])) with e0 e' he
      rcases eqv_scalar_or he with rfl | ⟨h1, h2⟩
      · split
        · exact trivial
        · rr_step' (call_rr hpred get hgett (show EVs [u0] [u] by
            simp [EVs, show equiv_value u0 u = true from hu])) with g0 g' hg
          obtain ⟨xs, hxs, hxr⟩ := hsubs
          rw [patterns_length_eq hxs]
          rr_step' (match_patterns_rr hR hpred S ih subs (hsub subs (by simp; omega)) subs2 rho v1 v2
            ta tb _ _ ⟨xs, hxs, hxr⟩ (unapplied_ev hg _)) with m m' hm
          exact MR.add hs hv hm
        · exact trivial
      · cases e0 <;> simp [scalar] at h1 <;> cases e' <;> simp [scalar] at h2 <;> exact trivial
end

end Stainless.Equivalent
