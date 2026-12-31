/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Props
import Stainless.Respects.CheckEquiv

/-!
# Simulation: the typing of a value

The definition of `has-type` simulates that of an equivalent question, by the shape of the type.
-/

namespace Stainless.Equivalent
open Stainless.Semantics
open Classical

theorem prim_nonscalar {v : Value} (t : Ty) (h : scalar v = false) : prim_has_type v t = false := by
  cases t <;> cases v <;> simp [scalar] at h <;> rfl

theorem prim_eq {v w : Value} (t : Ty) (h : EV v w) : prim_has_type v t = prim_has_type w t := by
  rcases eqv_scalar_or h with rfl | ⟨h1, h2⟩
  · rfl
  · rw [prim_nonscalar t h1, prim_nonscalar t h2]

theorem bag_elems_ev : ∀ {xs ys : List BagEntry}, EB xs ys → EVs (bag_elems xs) (bag_elems ys)
  | [], [], _ => by simp [bag_elems, EVs]
  | [], _ :: _, h => by simp [EB] at h
  | ⟨_, _⟩ :: _, [], h => by simp [EB] at h
  | ⟨x, n⟩ :: xs, ⟨y, m⟩ :: ys, h => by
    simp only [EB, bag_cons, Bool.and_eq_true] at h
    simp only [bag_elems, EVs, values_cons, Bool.and_eq_true]
    exact ⟨h.1.2, bag_elems_ev h.2⟩

theorem map_keys_ev : ∀ {xs ys : List MapEntry}, EM xs ys → EVs (map_keys xs) (map_keys ys)
  | [], [], _ => by simp [map_keys, EVs]
  | [], _ :: _, h => by simp [EM] at h
  | ⟨_, _⟩ :: _, [], h => by simp [EM] at h
  | ⟨k, x⟩ :: xs, ⟨l, y⟩ :: ys, h => by
    simp only [EM, map_cons, Bool.and_eq_true] at h
    simp only [map_keys, EVs, values_cons, Bool.and_eq_true]
    exact ⟨h.1.1, map_keys_ev h.2⟩

theorem decide_iff {p q : Prop} {_ : Decidable p} {_ : Decidable q} (h : p ↔ q) :
    decide p = decide q := by
  by_cases hp : p <;> simp [hp, h.symm]

theorem erase_param_types : ∀ ps : List Param, erase_all (param_types ps) = erase_params ps
  | [] => by simp [param_types, erase_all, erase_params]
  | .Param _ _ :: ps => by simp [param_types, erase_all, erase_params, erase_param_types ps]

/-- Resolving the types of parameters, or the parameters, erases to the same types. -/
theorem resolve_param_types {O : Oracle} (hO : O.Sound) (tenv : List TypeBinding) :
    ∀ ps : List Param,
      erase_all (O.resolve_all tenv (param_types ps)) = erase_params (O.resolve_params tenv ps)
  | [] => by rw [param_types, resolve_nil hO, resolve_params_nil hO]; rfl
  | .Param x t :: ps => by
    rw [param_types, resolve_cons hO, resolve_params_cons hO, erase_all, erase_params,
      resolve_param_types hO tenv ps]

/-- A type or a list of parameters matches itself, where no variable is bound. -/
theorem G.refl_nil {a : Option (List IdPair)} (h : Refl a) : G [] [] [] a := by
  obtain ⟨ps, hps, dps⟩ := h
  exact ⟨ps, hps, Rel.same dps fun x => by simp [lookup_eq, lookup_var, lk]⟩

section
variable {O : Oracle}

theorem distinct_eq (hV : RespectsValues O) {P : Program} :
    ∀ {xs ys : List Value}, EVs xs ys → ∀ fuel : Int,
      distinct_values O P fuel xs = distinct_values O P fuel ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EVs] at h
  | _ :: _, [], h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, fuel => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    have := hV.set_contains P fuel (without_functions xs) x (without_functions ys) y
    simp only [respects_set_contains, h.1, without_functions_ev h.2, Bool.and_self, Bool.not_true,
      Bool.false_or, decide_eq_true_eq] at this
    simp only [distinct_values, this, distinct_eq hV h.2 fuel, contains_function_eqv h.1]

theorem imp_distinct (hV : RespectsValues O) {P : Program} {d : Bool} {xs ys : List Value}
    (h : EVs xs ys) :
    Imp d (decide (∃ fuel : Int, decide (distinct_values O P fuel xs = .Ok true) = true))
      (decide (∃ fuel : Int, decide (distinct_values O P fuel ys = .Ok true) = true)) :=
  Imp.dec (fun _ ⟨f, hf⟩ => ⟨f, by rw [← distinct_eq hV h f]; exact hf⟩)
    (fun _ ⟨f, hf⟩ => ⟨f, by rw [distinct_eq hV h f]; exact hf⟩)

/-- Expressions that pair are inert alike. -/
theorem inert_expr_of_pair {ta tb : List TypeBinding} {rho : List IdPair} {e f : Expr}
    (h : pair_expr ta tb rho e f ≠ none) : inert_expr e = inert_expr f := by
  have l1 : inert_expr e = true → inert_expr f = true := fun he => by
    cases e <;> simp only [inert_expr, reduceCtorEq] at he <;>
      cases f <;> simp_all [pair_expr, inert_expr]
  have l2 : inert_expr f = true → inert_expr e = true := fun hf => by
    cases f <;> simp only [inert_expr, reduceCtorEq] at hf <;>
      cases e <;> simp_all [pair_expr, inert_expr]
  cases h1 : inert_expr e <;> cases h2 : inert_expr f <;> simp_all

/-- Whether a closure is admitted at a type reads only the type's erasure. -/
theorem admitted_erase {P : Program} {t u : Ty} (h : erase t = erase u) (v : Value) :
    admitted O P t v = admitted O P u v := by
  simp only [admitted, admissible]; rw [h]

/-- Equivalent closures are admitted alike, at types that erase alike. -/
theorem admitted_equiv (hV : RespectsValues O) {P : Program} {t u : Ty}
    (ht : erase t = erase u) {ps1 ps2 : List Param} {b1 b2 : Expr} {cenv1 cenv2 : Env}
    {X : Option (List IdPair)} {ta tb : List TypeBinding} {rho pairs : List IdPair}
    (hj : join_pairs X (pair_expr ta tb rho b1 b2) = some pairs)
    (hv : EV (.ClosureV ps1 b1 cenv1) (.ClosureV ps2 b2 cenv2)) :
    admitted O P t (.ClosureV ps1 b1 cenv1) = admitted O P u (.ClosureV ps2 b2 cenv2) := by
  rw [admitted_erase ht]
  have hp : pair_expr ta tb rho b1 b2 ≠ none := fun h => by
    rw [h] at hj; cases X <;> simp [join_pairs] at hj
  have ha := hV.admits P (erase u) (.ClosureV ps1 b1 cenv1) (.ClosureV ps2 b2 cenv2)
  simp only [respects_admits, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at ha
  have ha' : O.admits P (erase u) (.ClosureV ps1 b1 cenv1) =
      O.admits P (erase u) (.ClosureV ps2 b2 cenv2) := by
    rcases ha with ha | ha
    · rw [hv] at ha; cases ha
    · exact ha
  simp only [admitted, admissible_ev P (O.lambdas P) u hv, inert_expr_of_pair hp, ha']

/-- The shapes of two equivalent values that the definition doesn't give the type to. -/
macro "other_shapes" : tactic => `(tactic| first
  | (intro v hs; cases v <;> simp [scalar] at hs <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _)
  | (intros; simp only [Oracle.rhsWith]; exact Imp.refl _ _))

/-- The typing at types that aren't type parameters, by their shapes. -/
theorem sim_has_type_shape (hO : O.Sound) (hV : RespectsValues O) {P : Program}
    {ta tb : List TypeBinding} {v1 v2 : List Binding} {rho : List IdPair} {v w : Value} {t u : Ty}
    (ht : ∀ x, t ≠ .TypeParameter x) (hv : EV v w) (hg : G rho v1 v2 (pair_shape ta tb rho t u))
    {d : Bool} {qa qa' : Question → Bool} (HG : GuardEq qa qa')
    (H : ∀ r r', QE r r' → Imp (d == pos r) (qa r) (qa' r')) :
    Imp d (O.rhsWith qa (.has_type P (.Env ta v1) v t))
      (O.rhsWith qa' (.has_type P (.Env tb v2) w u)) := by
  cases t
  case TypeParameter x => exact absurd rfl (ht x)
  case TupleType ts =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, hvs, rho, hg⟩
    all_goals other_shapes
  case SetType a =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case set =>
      intro _ _ xs ys htu hxs; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := id hg
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨rfl, hxs, rho, hg⟩)
        (imp_distinct hV hxs))
      simp only [env_types]; rw [resolve_type_eq hV hzs, htu]
    all_goals other_shapes
  case BagType a =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case bag =>
      intro _ _ xs ys htu hxs; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := id hg
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨rfl, hxs, rho, hg⟩)
        (imp_distinct hV (bag_elems_ev hxs)))
      simp only [env_types]; rw [resolve_type_eq hV hzs, htu]
    all_goals other_shapes
  case MapType a b =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    rw [G.join_iff] at hg
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ _ _ xs ys x y hk ht hxs hxy; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := hg.1
      obtain ⟨zs', hzs', -⟩ := hg.2
      refine Imp.and (Imp.of_eq ?_) ?_
      · simp only [env_types, resolve_type_eq hV hzs, resolve_type_eq hV hzs', hk, ht]; rfl
      exact Imp.and (Hpos H ⟨rfl, hxy, rho, hg.2⟩)
        (Imp.and (Hpos H ⟨rfl, hxs, ⟨rho, hg.1⟩, ⟨rho, hg.2⟩⟩)
          (imp_distinct hV (map_keys_ev hxs)))
    all_goals other_shapes
  case ArrayType a =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, hvs, rho, hg⟩)
        (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case FunctionType from_ to =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    rw [G.join_iff] at hg
    apply eqv_elim _ _ hv
    case closure =>
      intro ps b cta vars qs c ctb vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      obtain ⟨zs, hzs, -⟩ := hg.1
      obtain ⟨zt, hzt, -⟩ := hg.2
      have hf := ev_closure hj hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, hf, ⟨rho, hg.1⟩, ⟨rho, hg.2⟩⟩))
        (Imp.and (Imp.and (Hpos H ⟨rfl, hf, rho, hg.1⟩) (Hpos H (r := .congruent P _) (r' := .congruent P _) ⟨rfl, hf⟩))
          (Imp.of_eq (admitted_equiv hV ?_ hj hf)))
      · exact decide_iff (by
          simp only [env_types]
          rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs,
            resolve_all_eq' hV hzs])
      · simp only [env_types, resolve_function hO, erase, resolve_all_eq' hV hzs,
          resolve_type_eq hV hzt]
    all_goals other_shapes
  case ADTType s args =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    rename_i s' args'
    simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, -⟩, hga⟩ := hg
    obtain ⟨zs, hzs, -⟩ := id hga
    obtain ⟨zs0, hzs0⟩ := pair_types_nil hzs
    apply eqv_elim _ _ hv
    case adt =>
      intro c tps vs ws hvs
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      simp only [Oracle.rhsWith]
      rcases lookup_ctor cs c with ⟨_, s2, fields⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      rcases lookup_sort ss s with ⟨_, tparams, inv, _⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      simp only [env_types, resolve_all_eq' hV hzs]
      refine Imp.and (Imp.refl _ _) (Imp.and (Hpos H ⟨rfl, hvs, [], ?_⟩) ?_)
      · obtain ⟨xs, hx, hd⟩ := refl_params fields [] Diag.nil
          fun _ t _ rho hd => refl_type (TEq.bind tparams hzs) hd t
        exact ⟨xs, hx, rel_nil_any _ _⟩
      cases inv <;> simp only []
      · exact Imp.refl _ _
      · exact Hpos H ⟨rfl, rfl, ⟨zs0, hzs0⟩, ev_adt hvs⟩
    all_goals other_shapes
  case RefinementType x a p =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    rename_i y b q
    rw [G.join_iff] at hg
    simp only [Oracle.rhsWith, env_bind]
    exact Imp.and (Hpos H ⟨rfl, hv, rho, hg.1⟩) (Hpos H ⟨rfl, _, hg.2.cons x y hv⟩)
  case PropType =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case PiType ps to =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    have hg' := G.join_iff.mp hg
    apply eqv_elim _ _ hv
    case closure =>
      intro ps0 b cta vars qs0 c ctb vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      obtain ⟨zs, hzs, -⟩ := hg'.1
      obtain ⟨zt, hzt, -⟩ := hg'.2
      have hf := ev_closure hj hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, hf, rho, hg⟩))
        (Imp.and (Imp.and (Hpos H ⟨rfl, hf, rho, hg'.1⟩) (Hpos H (r := .congruent P _) (r' := .congruent P _) ⟨rfl, hf⟩))
          (Imp.of_eq (admitted_equiv hV ?_ hj hf)))
      · exact decide_iff (by
          simp only [env_types]
          rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs,
            resolve_params_eq hV hO hzs])
      · simp only [env_types, resolve_pi hO, erase, resolve_params_eq hV hO hzs,
          resolve_type_eq hV hzt]
    all_goals other_shapes
  case SigmaType ps to =>
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, hvs, rho, hg⟩
    all_goals other_shapes
  all_goals
    unfold pair_shape at hg; split at hg <;> try exact (G.not_none hg).elim
    try simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at hg
    first
      | (simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))
      | (obtain ⟨⟨rfl, -⟩, rfl, -⟩ := hg
         simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))

/-- The typing at matching types, reading the types that type parameters are bound to through:
by induction on the sizes of the type environments. -/
theorem sim_has_type_k (hO : O.Sound) (hV : RespectsValues O) : ∀ (n : Nat)
    (ta tb : List TypeBinding), sizeOf ta + sizeOf tb < n → ∀ {P : Program} {v1 v2 : List Binding}
    {rho : List IdPair} {v w : Value} {t u : Ty}, EV v w → G rho v1 v2 (pair_type ta tb rho t u) →
    ∀ {d : Bool} {qa qa' : Question → Bool}, GuardEq qa qa' →
    (∀ r r', QE r r' → Imp (d == pos r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa (.has_type P (.Env ta v1) v t))
      (O.rhsWith qa' (.has_type P (.Env tb v2) w u)) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro ta tb hn P v1 v2 rho v w t u hv hG d qa qa' HG H
    by_cases hbt : bound ta t = true
    · obtain ⟨x, rfl⟩ := bound_tp hbt
      obtain ⟨a1, t1, tenv, hl1⟩ := bound_iff.1 hbt
      have hs1 := lookup_type_size hl1
      rw [Oracle.rhsWith_tparam qa (env := .Env ta v1) hl1]
      by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_tparam qa' (env := .Env tb v2) hl2]
        rw [pair_type_bound rho hl1 hl2] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type tenv uenv [] t1 u1 with
        | none => rw [hp] at hx; cases hx
        | some ps => exact ih tenv uenv (by omega) hv ⟨ps, hp, rel_nil_any _ _⟩ HG H
      · rw [pair_type_unfold, if_pos hbt, if_neg hbu] at hG
        simp only [unfold_left_eq, hl1] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type tenv tb [] t1 u with
        | none => rw [hp] at hx; cases hx
        | some ps =>
          rw [hp] at hx
          cases ps with
          | nil => exact ih tenv tb (by omega) hv ⟨[], hp, rel_nil_pairs _ _⟩ HG H
          | cons _ _ => simp [closed_pairs] at hx
    · by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_tparam qa' (env := .Env tb v2) hl2]
        rw [pair_type_unfold, if_neg hbt, if_pos hbu] at hG
        simp only [unfold_right_eq, hl2] at hG
        obtain ⟨xs, hx, -⟩ := hG
        cases hp : pair_type ta uenv [] t u1 with
        | none => rw [hp] at hx; cases hx
        | some ps =>
          rw [hp] at hx
          cases ps with
          | nil => exact ih ta uenv (by omega) hv ⟨[], hp, rel_nil_pairs _ _⟩ HG H
          | cons _ _ => simp [closed_pairs] at hx
      · by_cases ht : ∃ x, t = .TypeParameter x
        · obtain ⟨x, rfl⟩ := ht
          have hl1 := lookup_none_of_not_bound hbt
          by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            have hl2 := lookup_none_of_not_bound hbu
            rw [pair_type_unbound rho hl1 hl2] at hG
            obtain ⟨e, -⟩ := G.pairs_if.1 hG
            simp only [decide_eq_true_eq] at e; subst e
            rw [Oracle.rhsWith_tparam_none qa (env := .Env ta v1) hl1,
              Oracle.rhsWith_tparam_none qa' (env := .Env tb v2) hl2]
            apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
          · rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)] at hG
            exact absurd hG G.not_none
        · rw [pair_type_unfold, if_neg hbt, if_neg hbu] at hG
          exact sim_has_type_shape hO hV (fun x h => ht ⟨x, h⟩) hv hG HG H

theorem sim_has_type (hO : O.Sound) (hV : RespectsValues O) {P : Program} {env : Env} {v : Value} {t : Ty}
    {q' : Question} (h : QE (.has_type P env v t) q') : Sim O pos (.has_type P env v t) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, rho, hg⟩ := h
  intro d qa qa' HG H
  exact sim_has_type_k hO hV _ ta tb (Nat.lt_succ_self _) hv hg HG H

end

end Stainless.Equivalent
