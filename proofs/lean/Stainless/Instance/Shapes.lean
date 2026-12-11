/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Functions
import Stainless.Instance.Rules

/-!
# The same up to type instantiation: the questions of shapes

The definitions of the questions of the shape of a value, of the shapes of lists of values and of
the shapes of the results of function values take the steps of questions that are the same up to
type instantiation. Shapes ignore the values of variables, so the scopes don't matter.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

theorem trs_append {S : Scope} {tys₁ tys₂ : List TypeBinding} :
    ∀ {a b c d : List Ty}, TRs S tys₁ a tys₂ b → TRs S tys₁ c tys₂ d →
      TRs S tys₁ (append_types a c) tys₂ (append_types b d)
  | _, _, _, _, .nil, h => by simp only [append_types]; exact h
  | _, _, _, _, .cons h1 h2, h => by simp only [append_types]; exact .cons h1 (trs_append h2 h)

section
variable {O : Oracle}

theorem steps_has_shape (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env}
    {v : Value} {t : Ty} {q' : Question} (h : QS (.has_shape P env v t) q') :
    Steps O (.has_shape P env v t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht⟩ := h
  cases ht
  case unfoldL a u0 uenv he h1 h3 =>
    exact .inr (.inl ⟨.has_shape P (.Env uenv []) v u0,
      fun qa => by simp only [Oracle.rhsWith, env_types, h1],
      ⟨⟨rfl, hP⟩, hv, Scope.none, h3⟩⟩)
  case unfoldR x a u0 uenv he h3 h1 =>
    refine .inr (.inr ⟨.has_shape P (.Env uenv []) w u0,
      fun qa => by simp only [Oracle.rhsWith, env_types, h1],
      ⟨⟨rfl, hP⟩, hv, Scope.none, h3⟩, ?_⟩)
    have := lookup_type_size h1
    simp only [TypeBinding.TypeBinding.sizeOf_spec] at this
    simp only [tsize]
    omega
  all_goals refine .inl ⟨pos, fun d qa qa' H => ?_⟩
  case free x h1 h2 =>
    simp only [Oracle.rhsWith, env_types, h1, h2]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case param h3 h1 h2 =>
    simp only [Oracle.rhsWith, env_types, h1, h2]
    exact Hpos H ⟨⟨rfl, hP⟩, hv, Scope.all, h3⟩
  case tupleType_ h1 =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨⟨rfl, hP⟩, hvs, S, h1⟩
    all_goals other_shapes
  case setType_ h1 =>
    apply eqv_elim _ _ hv
    case set =>
      intro _ _ xs ys hxs _; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1⟩) (imp_distinct hR hxs)
    all_goals other_shapes
  case bagType_ h1 =>
    apply eqv_elim _ _ hv
    case bag =>
      intro _ _ xs ys hxs _; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1⟩) (imp_distinct hR (bag_elems_ev hxs))
    all_goals other_shapes
  case mapType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ _ _ xs ys x y hxs hxy _ _; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxy, S, h2⟩)
        (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1, h2⟩) (imp_distinct hR (map_keys_ev hxs)))
    all_goals other_shapes
  case arrayType_ h1 =>
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hvs, S, h1⟩) (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case functionType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case closure =>
      intro S' ps qs b c ctys₁ ctys₂ vars₁ vars₂ hp hb hc; simp only [Oracle.rhsWith]
      have hf := ev_closure hp hb hc
      refine Imp.and (Imp.of_eq ?_) (Hpos H ⟨⟨rfl, hP⟩, hf, S, h1, h2⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, prs_resolve hO hp,
          trs_resolve hO h1])
    all_goals other_shapes
  case aDTType_ s args₁ args₂ h1 =>
    apply eqv_elim _ _ hv
    case adt =>
      intro c tps vs ws hvs
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      simp only [Oracle.rhsWith, env_types]
      rcases lookup_ctor cs c with ⟨_, s2, fields⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      rcases lookup_sort ss s with ⟨_, tparams, inv, _⟩ | _ | _ <;> simp only [] <;>
        (try exact Imp.refl _ _)
      exact Imp.and (Imp.and (Imp.refl _ _) (Imp.of_eq (decide_iff
        (by rw [trs_resolve hO h1])))) (Hpos H ⟨⟨rfl, hP⟩, hvs,
        Scope.all, trs_refl (ter_bind tparams h1) (param_types fields) fun _ => trivial⟩)
    all_goals other_shapes
  case refinementType_ x _ _ _ _ h1 h2 =>
    simp only [Oracle.rhsWith]
    exact Hpos H ⟨⟨rfl, hP⟩, hv, S, h1⟩
  case propType_ =>
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case piType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case closure =>
      intro S' ps qs b c ctys₁ ctys₂ vars₁ vars₂ hp hb hc; simp only [Oracle.rhsWith]
      have hf := ev_closure hp hb hc
      refine Imp.and (Imp.of_eq ?_)
        (Hpos H ⟨⟨rfl, hP⟩, hf, Scope.none, prs_erase h1 _, tr_erase h2 _⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, prs_resolve hO hp,
          prs_resolve hO h1])
    all_goals other_shapes
  case sigmaType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Hpos H ⟨⟨rfl, hP⟩, hvs, Scope.none,
        trs_append (prs_erase h1 _) (.cons (tr_erase h2 _) .nil)⟩
    all_goals other_shapes
  all_goals
    simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv)

theorem sim_function_has_shape (hO : O.Sound) (hR : RespectsInstances O) {P : Program}
    {env : Env} {f : Value} {from_ : List Ty} {to : Ty} {q' : Question}
    (h : QS (.function_has_shape P env f from_ to) q') :
    SimS O polS (.function_has_shape P env f from_ to) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' g from' to'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hf, S, hfrom, hto⟩ := h
  intro d qa qa' H
  simp only [Oracle.rhsWith]
  refine imp_all3
    (fun vs fuel r hr => (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok hr)
    (fun vs fuel r' hr => (apply_rr' hO hR hP fuel hf (values_refl' vs)).ok' hr)
    (fun vs fuel r r' hrr => ?_)
  exact Imp.or (Imp.not (Hn H rfl ⟨⟨rfl, hP⟩, values_refl' vs, S, hfrom⟩))
    (Hp H rfl ⟨⟨rfl, hP⟩, hrr, S, hto⟩)

theorem sim_have_shapes {P : Program} {env : Env} {vs : List Value} {ts : List Ty}
    {q' : Question} (h : QS (.have_shapes P env vs ts) q') :
    SimS O pos (.have_shapes P env vs ts) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws us
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht⟩ := h
  intro d qa qa' H
  cases ht with
  | nil =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _
  | cons h1 h2 =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      (try exact Imp.refl _ _)
    exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, h1⟩) (Hpos H ⟨⟨rfl, hP⟩, hv.2, S, h2⟩)

theorem sim_all_have_shape {P : Program} {env : Env} {vs : List Value} {t : Ty}
    {q' : Question} (h : QS (.all_have_shape P env vs t) q') :
    SimS O pos (.all_have_shape P env vs t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, ht⟩) (Hpos H ⟨⟨rfl, hP⟩, hv.2, S, ht⟩)

theorem sim_bag_shape {P : Program} {env : Env} {xs : List BagEntry} {t : Ty} {q' : Question}
    (h : QS (.bag_has_shape P env xs t) q') : SimS O pos (.bag_has_shape P env xs t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨x, n⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y, m⟩, ys⟩ <;> simp [EB] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨rfl, hx⟩, hrest⟩ := hv
  exact Imp.and (Imp.and (Imp.refl _ _) (Hpos H ⟨⟨rfl, hP⟩, hx, S, ht⟩))
    (Hpos H ⟨⟨rfl, hP⟩, hrest, S, ht⟩)

theorem sim_map_shape {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty} {q' : Question}
    (h : QS (.map_has_shape P env xs t u) q') : SimS O pos (.map_has_shape P env xs t u) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys t' u'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hu⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> simp [EM] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨hk, hx⟩, hrest⟩ := hv
  exact Imp.and (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hk, S, ht⟩) (Hpos H ⟨⟨rfl, hP⟩, hx, S, hu⟩))
    (Hpos H ⟨⟨rfl, hP⟩, hrest, S, ht, hu⟩)

end

end Stainless.Instance
