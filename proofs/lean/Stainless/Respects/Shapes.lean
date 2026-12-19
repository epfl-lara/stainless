/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Types
import Stainless.Respects.Functions

/-!
# Simulation: the shapes of values

The definitions of the shapes of values, of lists of values and of the results of function
values simulate those of the same questions of equivalent values: shapes ignore the values of
the variables of the environment, so equivalent questions of shapes are at the same types.
-/

namespace Stainless.Equivalent
open Stainless.Semantics

section
variable {O : Oracle}

/-- The questions that the shapes of results consult positively: all but the shapes of the
arguments. -/
def polS : Question → Bool
  | .have_shapes .. => false
  | _ => true

/-- The shapes at types that aren't type parameters, by their shapes. -/
theorem sim_has_shape_shape (hO : O.Sound) (hV : RespectsValues O) {P : Program}
    {ta tb : List TypeBinding} {v1 v2 : List Binding} {rho : List IdPair} {ps0 : List IdPair}
    {v w : Value} {t u : Ty}
    (ht : ∀ x, t ≠ .TypeParameter x) (hv : EV v w) (hg : pair_shape ta tb rho t u = some ps0)
    {d : Bool} {qa qa' : Question → Bool} (HG : GuardEq qa qa')
    (H : ∀ r r', QE r r' → Imp (d == pos r) (qa r) (qa' r')) :
    Imp d (O.rhsWith qa (.has_shape P (.Env ta v1) v t))
      (O.rhsWith qa' (.has_shape P (.Env tb v2) w u)) := by
  cases t
  case TypeParameter x => exact absurd rfl (ht x)
  case TupleType ts =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, hvs, rho, _, hg⟩
    all_goals other_shapes
  case SetType a =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    apply eqv_elim _ _ hv
    case set =>
      intro _ _ xs ys _ hxs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, hxs, rho, _, hg⟩) (imp_distinct hV hxs)
    all_goals other_shapes
  case BagType a =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    apply eqv_elim _ _ hv
    case bag =>
      intro _ _ xs ys _ hxs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, hxs, rho, _, hg⟩) (imp_distinct hV (bag_elems_ev hxs))
    all_goals other_shapes
  case MapType a b =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    obtain ⟨_, _, h1, h2, -⟩ := join_some hg
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ _ _ xs ys x y _ _ hxs hxy; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, hxy, rho, _, h2⟩)
        (Imp.and (Hpos H ⟨rfl, hxs, ⟨rho, _, h1⟩, ⟨rho, _, h2⟩⟩) (imp_distinct hV (map_keys_ev hxs)))
    all_goals other_shapes
  case ArrayType a =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, hvs, rho, _, hg⟩) (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case FunctionType from_ to =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    obtain ⟨_, _, h1, h2, -⟩ := join_some hg
    apply eqv_elim _ _ hv
    case closure =>
      intro ps b cta vars qs c ctb vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      have hf := ev_closure hj hc
      refine Imp.and (Imp.of_eq (admitted_equiv hV hO ?_ hj hf))
        (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, hf, ⟨rho, _, h1⟩, ⟨rho, _, h2⟩⟩))
      · simp only [env_types, resolve_function hO, erase, resolve_all_eq' hV h1,
          resolve_type_eq hV h2]
      · exact decide_iff (by
          simp only [env_types]
          rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs,
            resolve_all_eq' hV h1])
    all_goals other_shapes
  case ADTType s args =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    obtain ⟨_, _, h1, h2, -⟩ := join_some hg
    obtain ⟨e, -⟩ := pairs_if_some h1
    simp only [decide_eq_true_eq] at e; subst e
    apply eqv_elim _ _ hv
    case adt =>
      intro c tps vs ws hvs
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      simp only [Oracle.rhsWith]
      rcases lookup_ctor cs c with ⟨_, s2, fields⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      rcases lookup_sort ss s with ⟨_, tparams, inv, _⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      have e : erase_all (O.resolve_all (env_types (.Env ta v1)) args) =
          erase_all (O.resolve_all (env_types (.Env tb v2)) _) := resolve_all_eq' hV h2
      obtain ⟨xs, hx, -⟩ := refl_types (param_types fields) [] Diag.nil
        fun t _ rho hd => refl_type (TEq.bind tparams h2) hd t
      exact Imp.and (Imp.of_eq (by rw [e]))
        (Hpos H ⟨rfl, hvs, [], xs, hx⟩)
    all_goals other_shapes
  case RefinementType x a p =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    obtain ⟨_, _, h1, -, -⟩ := join_some hg
    simp only [Oracle.rhsWith]
    exact Hpos H ⟨rfl, hv, rho, _, h1⟩
  case PropType =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case PiType ps to =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    rename_i params2 to2
    obtain ⟨_, _, h1, h2, -⟩ := join_some hg
    have e1 := resolve_params_eq hV hO h1
    have e2 := resolve_type_eq hV h2
    apply eqv_elim _ _ hv
    case closure =>
      intro ps0 b cta vars qs0 c ctb vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      have hf := ev_closure hj hc
      have eT : erase (O.resolve ta (.PiType ps to)) = erase (O.resolve tb (.PiType params2 to2)) := by
        simp only [resolve_pi hO, erase, e1, e2]
      simp only [env_types, env_vars] at e1 e2 ⊢
      simp only [e1, e2]
      refine Imp.and (Imp.of_eq (admitted_equiv hV hO eT hj hf))
        (Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, hf, ⟨[], _, closedN_erase_params _ _⟩,
          ⟨[], _, closedN_erase _ _⟩⟩))
      exact decide_iff (by
        rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hV hO hxs, e1])
    all_goals other_shapes
  case SigmaType ps to =>
    unfold pair_shape at hg; split at hg <;> try cases hg
    obtain ⟨_, _, h1, h2, -⟩ := join_some hg
    have e1 := resolve_params_eq hV hO h1
    have e2 := resolve_type_eq hV h2
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      simp only [env_types, env_vars] at e1 e2 ⊢
      rw [e1, e2]
      exact Hpos H ⟨rfl, hvs, [], _, closedN_erase_sigma _ _ _⟩
    all_goals other_shapes
  all_goals
    unfold pair_shape at hg; split at hg <;> try cases hg
    try simp only [join_some_iff] at hg
    first
      | (simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))
      | (obtain ⟨_, _, h1, h2, -⟩ := join_some hg
         obtain ⟨e1, -⟩ := pairs_if_some h1; obtain ⟨e2, -⟩ := pairs_if_some h2
         simp only [decide_eq_true_eq] at e1 e2; subst e1; subst e2
         simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv))

/-- The shapes at matching types, reading the types that type parameters are bound to through:
by induction on the sizes of the type environments. -/
theorem sim_has_shape_k (hO : O.Sound) (hV : RespectsValues O) : ∀ (n : Nat)
    (ta tb : List TypeBinding), sizeOf ta + sizeOf tb < n → ∀ {P : Program} {v1 v2 : List Binding}
    {rho ps : List IdPair} {v w : Value} {t u : Ty}, EV v w → pair_type ta tb rho t u = some ps →
    ∀ {d : Bool} {qa qa' : Question → Bool}, GuardEq qa qa' →
    (∀ r r', QE r r' → Imp (d == pos r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa (.has_shape P (.Env ta v1) v t))
      (O.rhsWith qa' (.has_shape P (.Env tb v2) w u)) := by
  intro n
  induction n with
  | zero => intro _ _ h; omega
  | succ n ih =>
    intro ta tb hn P v1 v2 rho ps0 v w t u hv hG d qa qa' HG H
    by_cases hbt : bound ta t = true
    · obtain ⟨x, rfl⟩ := bound_tp hbt
      obtain ⟨a1, t1, tenv, hl1⟩ := bound_iff.1 hbt
      have hs1 := lookup_type_size hl1
      rw [Oracle.rhsWith_hs_tparam qa (env := .Env ta v1) hl1]
      by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_hs_tparam qa' (env := .Env tb v2) hl2]
        rw [pair_type_bound rho hl1 hl2] at hG
        cases hp : pair_type tenv uenv [] t1 u1 with
        | none => rw [hp] at hG; cases hG
        | some ps => exact ih tenv uenv (by omega) hv hp HG H
      · rw [pair_type_unfold, if_pos hbt, if_neg hbu] at hG
        simp only [unfold_left_eq, hl1] at hG
        cases hp : pair_type tenv tb [] t1 u with
        | none => rw [hp] at hG; cases hG
        | some ps => exact ih tenv tb (by omega) hv hp HG H
    · by_cases hbu : bound tb u = true
      · obtain ⟨y, rfl⟩ := bound_tp hbu
        obtain ⟨a2, u1, uenv, hl2⟩ := bound_iff.1 hbu
        have hs2 := lookup_type_size hl2
        rw [Oracle.rhsWith_hs_tparam qa' (env := .Env tb v2) hl2]
        rw [pair_type_unfold, if_neg hbt, if_pos hbu] at hG
        simp only [unfold_right_eq, hl2] at hG
        cases hp : pair_type ta uenv [] t u1 with
        | none => rw [hp] at hG; cases hG
        | some ps => exact ih ta uenv (by omega) hv hp HG H
      · by_cases ht : ∃ x, t = .TypeParameter x
        · obtain ⟨x, rfl⟩ := ht
          have hl1 := lookup_none_of_not_bound hbt
          by_cases hu : ∃ y, u = .TypeParameter y
          · obtain ⟨y, rfl⟩ := hu
            have hl2 := lookup_none_of_not_bound hbu
            rw [Oracle.rhsWith_hs_tparam_none qa (env := .Env ta v1) hl1,
              Oracle.rhsWith_hs_tparam_none qa' (env := .Env tb v2) hl2]
            apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
          · rw [pair_type_unfold, if_neg hbt, if_neg hbu,
              pair_shape_tp_left _ _ _ _ _ (fun y h => hu ⟨y, h⟩)] at hG
            cases hG
        · rw [pair_type_unfold, if_neg hbt, if_neg hbu] at hG
          exact sim_has_shape_shape hO hV (fun x h => ht ⟨x, h⟩) hv hG HG H

theorem sim_has_shape (hO : O.Sound) (hV : RespectsValues O) {P : Program} {env : Env}
    {v : Value} {t : Ty} {q' : Question} (h : QE (.has_shape P env v t) q') :
    Sim O pos (.has_shape P env v t) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, rho, ps, hg⟩ := h
  intro d qa qa' HG H
  exact sim_has_shape_k hO hV _ ta tb (Nat.lt_succ_self _) hv hg HG H

theorem sim_function_has_shape (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {from_ : List Ty} {to : Ty} {q' : Question}
    (h : QE (.function_has_shape P env f from_ to) q') :
    Sim O polS (.function_has_shape P env f from_ to) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from' to'
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hf, hts, htu⟩ := h
  intro d qa qa' HG H
  simp only [Oracle.rhsWith]
  refine Imp.all3
    (fun vs fuel r hr => apply_fw hV HG.fw fuel hf (values_refl' vs) hr)
    (fun vs fuel r' hr => apply_bw hV HG.bw fuel hf (values_refl' vs) hr)
    (fun vs fuel r r' hrr => ?_)
  exact Imp.or (Imp.not (Hn H rfl ⟨rfl, values_refl' vs, hts⟩))
    (Hp H rfl ⟨rfl, hrr, htu⟩)

theorem sim_have_shapes {P : Program} {env : Env} {vs : List Value} {ts : List Ty}
    {q' : Question} (h : QE (.have_shapes P env vs ts) q') :
    Sim O pos (.have_shapes P env vs ts) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws us
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, hts⟩ := h
  intro d qa qa' HG H
  obtain ⟨rho, ps, hp⟩ := hts
  cases vs <;> cases ws <;> simp [EVs] at hv <;> cases ts <;> cases us <;>
    simp only [pair_types, reduceCtorEq] at hp <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨_, _, h1, h2, -⟩ := join_some hp
  exact Imp.and (Hpos H ⟨rfl, hv.1, rho, _, h1⟩) (Hpos H ⟨rfl, hv.2, rho, _, h2⟩)

theorem sim_all_have_shape {P : Program} {env : Env} {vs : List Value} {t : Ty}
    {q' : Question} (h : QE (.all_have_shape P env vs t) q') :
    Sim O pos (.all_have_shape P env vs t) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws u
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, hts⟩ := h
  intro d qa qa' HG H
  cases vs <;> cases ws <;> simp [EVs] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨rfl, hv.1, hts⟩) (Hpos H ⟨rfl, hv.2, hts⟩)

theorem sim_bag_shape {P : Program} {env : Env} {xs : List BagEntry} {t : Ty} {q' : Question}
    (h : QE (.bag_has_shape P env xs t) q') : Sim O pos (.bag_has_shape P env xs t) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys u
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, hts⟩ := h
  intro d qa qa' HG H
  rcases xs with _ | ⟨⟨x, n⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y, m⟩, ys⟩ <;> simp [EB] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨rfl, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Imp.refl _ _) (Hpos H ⟨rfl, hx, hts⟩))
    (Hpos H ⟨rfl, hr, hts⟩)

theorem sim_map_shape {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty} {q' : Question}
    (h : QE (.map_has_shape P env xs t u) q') : Sim O pos (.map_has_shape P env xs t u) q' := by
  obtain ⟨ta, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys t' u'
  obtain ⟨tb, v2⟩ := env'
  obtain ⟨rfl, hv, hts, hus⟩ := h
  intro d qa qa' HG H
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> simp [EM] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨hk, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Hpos H ⟨rfl, hk, hts⟩) (Hpos H ⟨rfl, hx, hus⟩))
    (Hpos H ⟨rfl, hr, hts, hus⟩)

end

end Stainless.Equivalent
