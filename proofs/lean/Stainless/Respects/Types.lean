/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Props
import Stainless.Respects.Erase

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
    have := hV.set_contains P fuel xs x ys y
    simp only [respects_set_contains, h.1, h.2, Bool.and_self, Bool.not_true, Bool.false_or,
      decide_eq_true_eq] at this
    simp only [distinct_values, this, distinct_eq hV h.2 fuel]

theorem imp_distinct (hV : RespectsValues O) {P : Program} {d : Bool} {xs ys : List Value}
    (h : EVs xs ys) :
    Imp d (decide (∃ fuel : Int, decide (distinct_values O P fuel xs = .Ok true) = true))
      (decide (∃ fuel : Int, decide (distinct_values O P fuel ys = .Ok true) = true)) :=
  Imp.dec (fun _ ⟨f, hf⟩ => ⟨f, by rw [← distinct_eq hV h f]; exact hf⟩)
    (fun _ ⟨f, hf⟩ => ⟨f, by rw [distinct_eq hV h f]; exact hf⟩)

/-- The shapes of two equivalent values that the definition doesn't give the type to. -/
macro "other_shapes" : tactic => `(tactic| first
  | (intro v hs; cases v <;> simp [scalar] at hs <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _)
  | (intros; simp only [Oracle.rhsWith]; exact Imp.refl _ _))

theorem sim_has_type (hO : O.Sound) (hV : RespectsValues O) {P : Program} {env : Env} {v : Value} {t : Ty}
    {q' : Question} (h : QE (.has_type P env v t) q') : Sim O pos (.has_type P env v t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rho, hg⟩ := h
  intro d qa qa' H
  cases t
  case TypeParameter x =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    simp only [G.pairs_if, decide_eq_true_eq] at hg
    obtain ⟨rfl, -⟩ := hg
    simp only [Oracle.rhsWith, env_types]
    rcases hl : lookup_type tys x with _ | ⟨_, a, uenv⟩ <;> simp only []
    · apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
    · exact Hpos H ⟨rfl, rfl, hv, [], G.refl_nil (refl_type Diag.nil a)⟩
  case TupleType ts =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, rfl, hvs, rho, hg⟩
    all_goals other_shapes
  case SetType a =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case set =>
      intro _ xs ys hxs; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := id hg
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨rfl, rfl, hxs, rho, hg⟩)
        (imp_distinct hV hxs))
      simp only [env_types]; rw [resolve_type_eq hO _ hzs]
    all_goals other_shapes
  case BagType a =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case bag =>
      intro _ xs ys hxs; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := id hg
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨rfl, rfl, hxs, rho, hg⟩)
        (imp_distinct hV (bag_elems_ev hxs)))
      simp only [env_types]; rw [resolve_type_eq hO _ hzs]
    all_goals other_shapes
  case MapType a b =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    rw [G.join_iff] at hg
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ xs ys x y hxs hxy; simp only [Oracle.rhsWith]
      obtain ⟨zs, hzs, -⟩ := hg.1
      obtain ⟨zs', hzs', -⟩ := hg.2
      refine Imp.and (Imp.of_eq ?_) ?_
      · simp only [env_types, resolve_type_eq hO _ hzs, resolve_type_eq hO _ hzs']; rfl
      exact Imp.and (Hpos H ⟨rfl, rfl, hxy, rho, hg.2⟩)
        (Imp.and (Hpos H ⟨rfl, rfl, hxs, ⟨rho, hg.1⟩, ⟨rho, hg.2⟩⟩)
          (imp_distinct hV (map_keys_ev hxs)))
    all_goals other_shapes
  case ArrayType a =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, rfl, hvs, rho, hg⟩)
        (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case FunctionType from_ to =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    rw [G.join_iff] at hg
    apply eqv_elim _ _ hv
    case closure =>
      intro ps b ctys vars qs c vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      obtain ⟨zs, hzs, -⟩ := hg.1
      have hf := ev_closure (tys := ctys) hj hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, rfl, hf, ⟨rho, hg.1⟩, ⟨rho, hg.2⟩⟩))
        (Hpos H ⟨rfl, rfl, hf, rho, hg.1⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hO _ hxs,
          resolve_all_eq hO _ hzs])
    all_goals other_shapes
  case ADTType s args =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at hg
    obtain ⟨⟨rfl, -⟩, ⟨rfl, -⟩, -⟩ := hg
    apply eqv_elim _ _ hv
    case adt =>
      intro c tps vs ws hvs
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      simp only [Oracle.rhsWith]
      rcases lookup_ctor cs c with ⟨_, s2, fields⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      rcases lookup_sort ss s with ⟨_, tparams, inv, _⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      refine Imp.and (Imp.refl _ _) (Imp.and (Hpos H ⟨rfl, rfl, hvs, [], G.refl_nil
        (refl_params fields [] Diag.nil fun x t _ rho hd => refl_type hd t)⟩) ?_)
      cases inv <;> simp only []
      · exact Imp.refl _ _
      · exact Hpos H ⟨rfl, rfl, rfl, rfl, ev_adt hvs⟩
    all_goals other_shapes
  case RefinementType x a p =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    rename_i y b q
    rw [G.join_iff] at hg
    simp only [Oracle.rhsWith, env_bind]
    exact Imp.and (Hpos H ⟨rfl, rfl, hv, rho, hg.1⟩) (Hpos H ⟨rfl, rfl, _, hg.2.cons x y hv⟩)
  case PropType =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case PiType ps to =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    have hg' := G.join_iff.mp hg
    apply eqv_elim _ _ hv
    case closure =>
      intro ps0 b ctys vars qs0 c vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      obtain ⟨zs, hzs, -⟩ := hg'.1
      have hf := ev_closure (tys := ctys) hj hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, rfl, hf, rho, hg⟩))
        (Hpos H ⟨rfl, rfl, hf, rho, hg'.1⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hO _ hxs,
          resolve_params_eq hO _ hzs])
    all_goals other_shapes
  case SigmaType ps to =>
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, rfl, hvs, rho, hg⟩
    all_goals other_shapes
  all_goals
    unfold pair_type at hg; split at hg <;> try exact (G.not_none hg).elim
    try simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at hg
    first
      | (simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))
      | (obtain ⟨⟨rfl, -⟩, rfl, -⟩ := hg
         simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))

end

end Stainless.Equivalent
