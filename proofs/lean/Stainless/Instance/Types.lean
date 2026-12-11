/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Questions

/-!
# The same up to type instantiation: the questions of types

The definitions of the questions of the type of a value, and of the types of lists of values,
take the steps of questions that are the same up to type instantiation.
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

open Classical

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

section
variable {O : Oracle} {d : Bool} {qa qa' : Question → Bool} {pol : Question → Bool}

/-- The order of the answers to the questions that `pol` makes positive. -/
theorem Hp (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r')) {r r' : Question}
    (hp : pol r = true) (h : QS r r') : Imp d (qa r) (qa' r') := by
  simpa [hp] using H r r' h

/-- The order of the answers to the questions that `pol` makes negative. -/
theorem Hn (H : ∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r')) {r r' : Question}
    (hp : pol r = false) (h : QS r r') : Imp (!d) (qa r) (qa' r') := by
  have := H r r' h
  rw [hp] at this
  cases d <;> simpa using this

theorem Hpos (H : ∀ r r', QS r r' → Imp (d == pos r) (qa r) (qa' r')) {r r' : Question}
    (h : QS r r') : Imp d (qa r) (qa' r') := Hp H rfl h

end

section
variable {O : Oracle}

theorem distinct_eq (hR : RespectsInstances O) {P : Program} :
    ∀ {xs ys : List Value}, EVs xs ys → ∀ fuel : Int,
      distinct_values O P fuel xs = distinct_values O P fuel ys
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp [EVs] at h
  | _ :: _, [], h, _ => by simp [EVs] at h
  | x :: xs, y :: ys, h, fuel => by
    simp only [EVs, values_cons, Bool.and_eq_true] at h
    simp only [distinct_values, set_contains_eq hR h.2 h.1, distinct_eq hR h.2 fuel]

theorem imp_distinct (hR : RespectsInstances O) {P : Program} {d : Bool} {xs ys : List Value}
    (h : EVs xs ys) :
    Imp d (decide (∃ fuel : Int, decide (distinct_values O P fuel xs = .Ok true) = true))
      (decide (∃ fuel : Int, decide (distinct_values O P fuel ys = .Ok true) = true)) :=
  Imp.dec (fun _ ⟨f, hf⟩ => ⟨f, by rw [← distinct_eq hR h f]; exact hf⟩)
    (fun _ ⟨f, hf⟩ => ⟨f, by rw [distinct_eq hR h f]; exact hf⟩)

/-! ## Lists of values -/

theorem sim_have_types {P : Program} {env : Env} {vs : List Value} {ts : List Ty} {q' : Question}
    (h : QS (.have_types P env vs ts) q') : SimS O pos (.have_types P env vs ts) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws us
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hr⟩ := h
  intro d qa qa' H
  cases ht with
  | nil =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _
  | cons h1 h2 =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      (try exact Imp.refl _ _)
    exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, h1, hr⟩) (Hpos H ⟨⟨rfl, hP⟩, hv.2, S, h2, hr⟩)

theorem sim_params {P : Program} {env : Env} {vs : List Value} {ps : List Param} {q' : Question}
    (h : QS (.params_have_types P env vs ps) q') :
    SimS O pos (.params_have_types P env vs ps) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws qs
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hr⟩ := h
  intro d qa qa' H
  cases ht with
  | nil =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _
  | cons h1 h2 =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith, env_bind] <;>
      (try exact Imp.refl _ _)
    exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, h1, hr⟩)
      (Hpos H ⟨⟨rfl, hP⟩, hv.2, _, h2, hr.bind _ (ev_iff.1 hv.1)⟩)

theorem sim_all_have_type {P : Program} {env : Env} {vs : List Value} {t : Ty} {q' : Question}
    (h : QS (.all_have_type P env vs t) q') : SimS O pos (.all_have_type P env vs t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hr⟩ := h
  intro d qa qa' H
  cases vs <;> cases ws <;> simp [EVs] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, ht, hr⟩) (Hpos H ⟨⟨rfl, hP⟩, hv.2, S, ht, hr⟩)

theorem sim_bag {P : Program} {env : Env} {xs : List BagEntry} {t : Ty} {q' : Question}
    (h : QS (.bag_has_type P env xs t) q') : SimS O pos (.bag_has_type P env xs t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hr⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨x, n⟩, xs⟩ <;> rcases ys with _ | ⟨⟨y, m⟩, ys⟩ <;> simp [EB] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨rfl, hx⟩, hrest⟩ := hv
  exact Imp.and (Imp.and (Imp.refl _ _) (Hpos H ⟨⟨rfl, hP⟩, hx, S, ht, hr⟩))
    (Hpos H ⟨⟨rfl, hP⟩, hrest, S, ht, hr⟩)

theorem sim_map {P : Program} {env : Env} {xs : List MapEntry} {t u : Ty} {q' : Question}
    (h : QS (.map_has_type P env xs t u) q') : SimS O pos (.map_has_type P env xs t u) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ys t' u'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hu, hr⟩ := h
  intro d qa qa' H
  rcases xs with _ | ⟨⟨k, x⟩, xs⟩ <;> rcases ys with _ | ⟨⟨l, y⟩, ys⟩ <;> simp [EM] at hv <;>
    simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
  obtain ⟨⟨hk, hx⟩, hrest⟩ := hv
  exact Imp.and (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hk, S, ht, hr⟩) (Hpos H ⟨⟨rfl, hP⟩, hx, S, hu, hr⟩))
    (Hpos H ⟨⟨rfl, hP⟩, hrest, S, ht, hu, hr⟩)

theorem sim_sigma {P : Program} {env : Env} {vs : List Value} {ps : List Param} {to : Ty}
    {q' : Question} (h : QS (.sigma_has_type P env vs ps to) q') :
    SimS O pos (.sigma_has_type P env vs ps to) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' ws qs to'
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, S', hp, ht, hsub, hr⟩ := h
  intro d qa qa' H
  cases hp with
  | nil =>
    rcases vs with _ | ⟨v, _ | ⟨v', vs⟩⟩ <;> rcases ws with _ | ⟨w, _ | ⟨w', ws⟩⟩ <;>
      simp [EVs] at hv <;> simp only [Oracle.rhsWith] <;> (try exact Imp.refl _ _)
    exact Hpos H ⟨⟨rfl, hP⟩, hv, S', ht,
      hr.mono fun y hy => (hsub y hy).resolve_left (by simp [param_ids])⟩
  | cons h1 h2 =>
    cases vs <;> cases ws <;> simp [EVs] at hv <;> simp only [Oracle.rhsWith, env_bind] <;>
      (try exact Imp.refl _ _)
    refine Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv.1, S, h1, hr⟩)
      (Hpos H ⟨⟨rfl, hP⟩, hv.2, _, S', h2, ht, fun y hy => ?_, hr.bind _ (ev_iff.1 hv.1)⟩)
    rcases hsub y hy with h | h
    · simp only [param_ids, List.mem_cons] at h
      rcases h with h | h
      · exact .inr (.inl h)
      · exact .inl h
    · exact .inr (.inr h)

/-! ## The type of a value -/

/-- The shapes of two values that the definition doesn't give the type to. -/
macro "other_shapes" : tactic => `(tactic| first
  | (intro v hs; cases v <;> simp [scalar] at hs <;> simp only [Oracle.rhsWith] <;>
      exact Imp.refl _ _)
  | (intros; simp only [Oracle.rhsWith]; exact Imp.refl _ _))

theorem steps_has_type (hO : O.Sound) (hR : RespectsInstances O) {P : Program} {env : Env}
    {v : Value} {t : Ty} {q' : Question} (h : QS (.has_type P env v t) q') :
    Steps O (.has_type P env v t) q' := by
  obtain ⟨t1, v1⟩ := env
  cases q' <;> try exact h.elim
  rename_i P' env' w u
  obtain ⟨t2, v2⟩ := env'
  obtain ⟨⟨rfl, hP⟩, hv, S, ht, hr⟩ := h
  cases ht
  case unfoldL a u0 uenv he h1 h3 =>
    exact .inr (.inl ⟨.has_type P (.Env uenv []) v u0,
      fun qa => by simp only [Oracle.rhsWith, env_types, h1],
      ⟨⟨rfl, hP⟩, hv, Scope.none, h3, VRT.none _ _⟩⟩)
  case unfoldR x a u0 uenv he h3 h1 =>
    refine .inr (.inr ⟨.has_type P (.Env uenv []) w u0,
      fun qa => by simp only [Oracle.rhsWith, env_types, h1],
      ⟨⟨rfl, hP⟩, hv, Scope.none, h3, VRT.none _ _⟩, ?_⟩)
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
    exact Hpos H ⟨⟨rfl, hP⟩, hv, Scope.all, h3, VRT.nil _⟩
  case tupleType_ h1 =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]; exact Hpos H ⟨⟨rfl, hP⟩, hvs, S, h1, hr⟩
    all_goals other_shapes
  case setType_ h1 =>
    apply eqv_elim _ _ hv
    case set =>
      intro _ _ xs ys hxs he; simp only [Oracle.rhsWith]
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1, hr⟩)
        (imp_distinct hR hxs))
      simp only [env_types]; rw [he, tr_resolve hO h1]
    all_goals other_shapes
  case bagType_ h1 =>
    apply eqv_elim _ _ hv
    case bag =>
      intro _ _ xs ys hxs he; simp only [Oracle.rhsWith]
      refine Imp.and (Imp.of_eq (decide_iff ?_)) (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1, hr⟩)
        (imp_distinct hR (bag_elems_ev hxs)))
      simp only [env_types]; rw [he, tr_resolve hO h1]
    all_goals other_shapes
  case mapType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case map =>
      intro _ _ _ _ xs ys x y hxs hxy hk hv; simp only [Oracle.rhsWith]
      refine Imp.and (Imp.of_eq ?_) ?_
      · simp only [env_types, hk, hv, tr_resolve hO h1, tr_resolve hO h2]; rfl
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxy, S, h2, hr⟩)
        (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hxs, S, h1, h2, hr⟩) (imp_distinct hR (map_keys_ev hxs)))
    all_goals other_shapes
  case arrayType_ h1 =>
    apply eqv_elim _ _ hv
    case array =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hvs, S, h1, hr⟩) (Imp.of_eq (by rw [values_length_eq hvs]))
    all_goals other_shapes
  case functionType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case closure =>
      intro S' ps qs b c ctys₁ ctys₂ vars₁ vars₂ hp hb hc; simp only [Oracle.rhsWith]
      have hf := ev_closure hp hb hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨⟨rfl, hP⟩, hf, S, h1, h2, hr⟩))
        (Hpos H ⟨⟨rfl, hP⟩, hf, S, h1, hr⟩)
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
      refine Imp.and (Imp.and (Imp.refl _ _) (Imp.of_eq (decide_iff
        (by rw [trs_resolve hO h1])))) (Imp.and (Hpos H ⟨⟨rfl, hP⟩, hvs,
        Scope.all, prs_refl (ter_bind tparams h1) fields fun _ => trivial, VRT.nil _⟩) ?_)
      cases inv <;> simp only []
      · exact Imp.refl _ _
      · exact Hpos H ⟨⟨rfl, hP⟩, rfl, h1, ev_adt hvs⟩
    all_goals other_shapes
  case refinementType_ x _ _ _ _ h1 h2 =>
    simp only [Oracle.rhsWith, env_bind]
    exact Imp.and (Hpos H ⟨⟨rfl, hP⟩, hv, S, h1, hr⟩)
      (Hpos H ⟨⟨rfl, hP⟩, _, h2, hr.bind _ (ev_iff.1 hv)⟩)
  case propType_ =>
    simp only [Oracle.rhsWith]
    apply eqv_elim _ _ hv <;> intros <;> exact Imp.refl _ _
  case piType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case closure =>
      intro S' ps qs b c ctys₁ ctys₂ vars₁ vars₂ hp hb hc; simp only [Oracle.rhsWith]
      have hf := ev_closure hp hb hc
      refine Imp.and (Imp.and (Imp.of_eq ?_) (Hpos H ⟨⟨rfl, hP⟩, hf, S, h1, h2, hr⟩))
        (Hpos H ⟨⟨rfl, hP⟩, hf, S, h1, hr⟩)
      exact decide_iff (by
        simp only [env_types]
        rw [resolve_param_types hO, resolve_param_types hO, prs_resolve hO hp,
          prs_resolve hO h1])
    all_goals other_shapes
  case sigmaType_ h1 h2 =>
    apply eqv_elim _ _ hv
    case tuple =>
      intro vs ws hvs; simp only [Oracle.rhsWith]
      exact Hpos H ⟨⟨rfl, hP⟩, hvs, S, _, h1, h2, fun _ h => h, hr⟩
    all_goals other_shapes
  all_goals
    simp only [Oracle.rhsWith]; exact Imp.of_eq (prim_eq _ hv)

end

end Stainless.Instance
