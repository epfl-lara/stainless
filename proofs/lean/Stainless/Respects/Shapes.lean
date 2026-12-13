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

theorem sim_has_shape (hO : O.Sound) (hV : RespectsValues O) {P : Program} {env : Env}
    {v : Value} {t : Ty} {q' : Question} (h : QE (.has_shape P env v t) q') :
    Sim O pos (.has_shape P env v t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rfl⟩ := h
  intro d qa qa' H
  cases t
  case TypeParameter x =>
    simp only [Oracle.rhsWith, env_types]
    rcases hl : lookup_type tys x with _ | ⟨_, a, uenv⟩ <;> simp only []
    · apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
    · exact Hpos H ⟨rfl, rfl, hv, rfl⟩
  case TupleType ts =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, rfl, hvs, rfl⟩
    all_goals other_shapes
  case SetType a =>
    apply eqv_elim _ _ hv
    case set =>
      intro _ xs ys hxs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, rfl, hxs, rfl⟩) (imp_distinct hV hxs)
    all_goals other_shapes
  case BagType a =>
    apply eqv_elim _ _ hv
    case bag =>
      intro _ xs ys hxs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, rfl, hxs, rfl⟩) (imp_distinct hV (bag_elems_ev hxs))
    all_goals other_shapes
  case MapType a b =>
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ xs ys x y hxs hxy; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, rfl, hxy, rfl⟩)
        (Imp.and (Hpos H ⟨rfl, rfl, hxs, rfl, rfl⟩) (imp_distinct hV (map_keys_ev hxs)))
    all_goals other_shapes
  case ArrayType a =>
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨rfl, rfl, hvs, rfl⟩) (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case FunctionType from_ to =>
    apply eqv_elim _ _ hv
    case closure =>
      intro ps b ctys vars qs c vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      have hf := ev_closure (tys := ctys) hj hc
      refine Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, rfl, hf, rfl, rfl⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hO _ hxs])
    all_goals other_shapes
  case ADTType s args =>
    apply eqv_elim _ _ hv
    case adt =>
      intro c tps vs ws hvs
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      simp only [Oracle.rhsWith]
      rcases lookup_ctor cs c with ⟨_, s2, fields⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      rcases lookup_sort ss s with ⟨_, tparams, inv, _⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      exact Imp.and (Imp.refl _ _) (Hpos H ⟨rfl, rfl, hvs, rfl⟩)
    all_goals other_shapes
  case RefinementType x a p =>
    simp only [Oracle.rhsWith]
    exact Hpos H ⟨rfl, rfl, hv, rfl⟩
  case PropType =>
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case PiType ps to =>
    apply eqv_elim _ _ hv
    case closure =>
      intro ps0 b ctys vars qs0 c vars2 pairs hj hc; simp only [Oracle.rhsWith]
      obtain ⟨xs, ys, hxs, -, -⟩ := join_some hj
      have hf := ev_closure (tys := ctys) hj hc
      refine Imp.and (Imp.of_eq ?_) (Hpos H ⟨rfl, rfl, hf, rfl, rfl⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, resolve_params_eq hO _ hxs])
    all_goals other_shapes
  case SigmaType ps to =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨rfl, rfl, hvs, rfl⟩
    all_goals other_shapes
  all_goals simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv)

theorem sim_function_has_shape (hV : RespectsValues O) {P : Program} {env : Env} {f : Value}
    {from_ : List Ty} {to : Ty} {q' : Question}
    (h : QE (.function_has_shape P env f from_ to) q') :
    Sim O polS (.function_has_shape P env f from_ to) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from' to'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hf, rfl, rfl⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  refine Imp.all3
    (fun vs fuel r hr => (apply_rr' hV fuel hf (values_refl' vs)).ok hr)
    (fun vs fuel r' hr => (apply_rr' hV fuel hf (values_refl' vs)).ok' hr)
    (fun vs fuel r r' hrr => ?_)
  exact Imp.or (Imp.not (Hn H rfl ⟨rfl, rfl, values_refl' vs, rfl⟩))
    (Hp H rfl ⟨rfl, rfl, hrr, rfl⟩)

theorem sim_have_shapes {P : Program} {env : Env} {vs : List Value} {ts : List Ty}
    {q' : Question} (h : QE (.have_shapes P env vs ts) q') :
    Sim O pos (.have_shapes P env vs ts) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws us
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rfl⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;> cases ts <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨rfl, rfl, hv.1, rfl⟩) (Hpos H ⟨rfl, rfl, hv.2, rfl⟩)

theorem sim_all_have_shape {P : Program} {env : Env} {vs : List Value} {t : Ty}
    {q' : Question} (h : QE (.all_have_shape P env vs t) q') :
    Sim O pos (.all_have_shape P env vs t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rfl⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨rfl, rfl, hv.1, rfl⟩) (Hpos H ⟨rfl, rfl, hv.2, rfl⟩)

theorem sim_bag_shape {P : Program} {env : Env} {xs : List BagEntry} {t : Ty} {q' : Question}
    (h : QE (.bag_has_shape P env xs t) q') : Sim O pos (.bag_has_shape P env xs t) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys u
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rfl⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨x, n⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y, m⟩, ys⟩ <;> simp [EB] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨rfl, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Imp.refl _ _) (Hpos H ⟨rfl, rfl, hx, rfl⟩))
    (Hpos H ⟨rfl, rfl, hr, rfl⟩)

theorem sim_map_shape {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty} {q' : Question}
    (h : QE (.map_has_shape P env xs t u) q') : Sim O pos (.map_has_shape P env xs t u) q' := by
  obtain ⟨tys, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys t' u'
  obtain ⟨tys', v2⟩ := env'
  obtain ⟨rfl, rfl, hv, rfl, rfl⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> simp [EM] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨hk, hx⟩, hr⟩ := hv
  exact Imp.and (Imp.and (Hpos H ⟨rfl, rfl, hk, rfl⟩) (Hpos H ⟨rfl, rfl, hx, rfl⟩))
    (Hpos H ⟨rfl, rfl, hr, rfl, rfl⟩)

end

end Stainless.Equivalent
