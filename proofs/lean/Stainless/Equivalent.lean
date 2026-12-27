/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Equivalent.Basic

/-!
# Evaluation respects equivalence

Evaluation gives equivalent results to two expressions that match, in environments that give
equivalent values to the variables that the match pairs, when the oracle answers alike on
equivalent values (`eval_respects`). It follows that equivalent closures have equivalent results
on equivalent arguments (`apply_respects`), and that a function does (`call_respects`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-! ### Arrays and match cases -/

section
variable {O : Oracle} {P : Program} {gd : Bool} {n : Int}

theorem eqv_array {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR EVs (eval_array O P gd n E a) (eval_array O P gd n E' a') := by
  rw [eval_array, eval_array]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl values_refl' _
    | assumption
    | exact trivial

theorem eqv_index {E E' : Env} {a a' : Expr} (h : RR EV (eval O P gd n E a) (eval O P gd n E' a')) :
    RR Eq (eval_index O P gd n E a) (eval_index O P gd n E' a') := by
  rw [eval_index, eval_index]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

variable {rho : List IdPair} {v1 v2 : List Binding} {ta tb : List TypeBinding}

theorem eqv_entries : ∀ (es fs : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ f, G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)) →
    G rho v1 v2 (pair_array_entries ta tb rho es fs) →
    RR EE (eval_entries O P gd n (.Env ta v1) es) (eval_entries O P gd n (.Env tb v2) fs)
  | [], [], _, _ => by rw [eval_entries, eval_entries]; exact trivial
  | [], _ :: _, _, h => by simp only [pair_array_entries] at h; exact (G.not_none h).elim
  | .ArrayEntry _ _ :: _, [], _, h => by
    simp only [pair_array_entries] at h; exact (G.not_none h).elim
  | .ArrayEntry i e :: es, .ArrayEntry j f :: fs, ih, h => by
    simp only [pair_array_entries, G.join_iff, G.pairs_if, decide_eq_true_eq] at h
    obtain ⟨⟨rfl, -⟩, he, hes⟩ := h
    rw [eval_entries, eval_entries]
    rr_step (ih i e List.mem_cons_self f he) with w hw
    rr_step (eqv_entries es fs (fun i a ha => ih i a (List.mem_cons_of_mem _ ha)) hes) with ws hws
    exact ⟨rfl, hw, hws⟩

end

/-! ### The cases of evaluation -/

/-- The oracle decides the assumptions of matching propositions in environments that give
equivalent values to the variables that the match pairs alike, as it respects the equivalence. -/
theorem _root_.Stainless.Semantics.Oracle.Respects.guard {O : Oracle} (hR : O.Respects) (P : Program)
    (rho : List IdPair) (v1 v2 : List Binding) (ta tb : List TypeBinding) (p q : Expr)
    (h : G rho v1 v2 (pair_expr ta tb rho p q)) :
    O.assumption_holds P (capture (.Env ta v1) p) p = O.assumption_holds P (capture (.Env tb v2) q) q ∧
      O.assumption_fails P (capture (.Env ta v1) p) p = O.assumption_fails P (capture (.Env tb v2) q) q := by
  have := hR.assumption P (capture (.Env ta v1) p) p (capture (.Env tb v2) q) q
  have hev : EV _ _ := prop_ev h
  simp only [respects_assumption, hev, Bool.not_true, Bool.false_or, Bool.and_eq_true,
    beq_iff_eq, decide_eq_true_eq] at this
  exact this


section
variable {O : Oracle} {P : Program} {gd : Bool} {n : Int} (hR : O.Respects)
  (hpred : 0 < n → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd (n - 1) (.Env ta v1) e) (eval O P gd (n - 1) (.Env tb v2) f))
include hR hpred

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for a subexpression, whose match is an assumption. -/
macro "ih_sub" : term => `(ih _ (by omega) _ _ _ _ _ _ (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for the expressions of a list. -/
macro "ih_list" : term => `(fun a ha f hG =>
  ih a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG)

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for the expressions of a list of pairs. -/
macro "ih_pairs" : term => `(fun a b hm =>
  And.intro (fun f hG => ih a (by have := pair_size hm; omega) f _ _ _ _ _ hG)
    (fun f hG => ih b (by have := pair_size hm; omega) f _ _ _ _ _ hG))

set_option hygiene false in
/-- One step of `eval_step`: the subexpressions are smaller than `s`. -/
macro "eqv_auto" : tactic => `(tactic| repeat' (first
  | exact RR.refl_ev _
  | exact trivial
  | exact ih_sub
  | rr_step ih_sub with w hw
  | (rr_step (eqv_bool ih_sub) with b' hb; subst hb)
  | (rr_step (eqv_int ih_sub) with b' hb; subst hb)
  | (rr_step (eqv_rm ih_sub) with b' hb; subst hb)
  | (rr_step (eqv_string ih_sub) with b' hb; subst hb)
  | rr_step (eqv_set ih_sub) with w hw
  | rr_step (eqv_bag ih_sub) with w hw
  | rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
  | exact eqv_and _ _ ih_list (by assumption)
  | exact eqv_or _ _ ih_list (by assumption)
  | exact plus_rr (by assumption) (by assumption)
  | exact minus_rr (by assumption) (by assumption)
  | exact times_rr (by assumption) (by assumption)
  | exact div_rr (by assumption) (by assumption)
  | exact rem_rr (by assumption) (by assumption)
  | exact mod_rr (by assumption) (by assumption)
  | exact neg_rr (by assumption)
  | (rr_step (lt_rr (by assumption) (by assumption)) with b' hb; subst hb)
  | (rr_step (le_rr (by assumption) (by assumption)) with b' hb; subst hb)
  | exact bv_binary_rr _ (by assumption) (by assumption)
  | exact bv_cast_rr _ (by assumption)
  | exact fp_rel_rr _ (by assumption) (by assumption)
  | exact fp_binary_rr _ _ (by assumption) (by assumption)
  | exact fp_class_rr _ (by assumption)
  | (rr_step (fp_cast_rr _ _ _ (by assumption)) with b' hb; subst hb)
  | (apply eqv_elim _ _ hw <;> clear hw
     case tuple => intros; repeat' (first | exact trivial | split)
     case closure => intros; repeat' (first | exact trivial | split)
     case set => intros; repeat' (first | exact trivial | split)
     case bag => intros; repeat' (first | exact trivial | split)
     case map => intros; repeat' (first | exact trivial | split)
     case adt => intros; repeat' (first | exact trivial | split)
     case array => intros; repeat' (first | exact trivial | split)
     case prop => intros; repeat' (first | exact trivial | split)
     intro _ _)
  | split))

set_option hygiene false in
/-- The start of a case of `eval_step`: the other expression has the same constructor, and its
parts match. -/
macro "eqv_pre" : tactic => `(tactic| (
  split at h
  rotate_left
  · exact (G.not_none h).elim
  try simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at h
  try split_ands
  try subst_vars
  rw [eval, eval]
  try simp only [env_bind, env_vars, env_types]))

set_option hygiene false in
/-- A proposition evaluates to itself, with its environment. -/
macro "prop_case" : tactic => `(tactic| (
  split at h
  rotate_left
  · exact (G.not_none h).elim
  rw [eval, eval]
  exact prop_ev (by unfold pair_expr; exact h)))

/-- A scalar on which both sides are stuck. -/
macro "scalar_stuck" : tactic =>
  `(tactic| (intro v hs; cases v <;> simp [scalar] at hs <;> exact trivial))

/-- Evaluating matching cases on equivalent values, with related results when no case applies,
gives related results. -/
theorem eval_cases_rr (S : Nat) (ih : ∀ e : Expr, sizeOf e < S → ∀ (f : Expr) (rho : List IdPair)
    (v1 v2 : List Binding) (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)) :
    ∀ (cs ds : List MatchCase) (rho : List IdPair) (v1 v2 : List Binding) (ta tb : List TypeBinding)
      (v w : Value) (r r' : Result Value), sizeOf cs < S → G rho v1 v2 (pair_cases ta tb rho cs ds) →
      EV v w → RR EV r r' →
      RR EV (eval_cases O P gd n (.Env ta v1) v cs r) (eval_cases O P gd n (.Env tb v2) w ds r')
  | [], [], _, _, _, _, _, _, _, _, _, _, _, _, hr => by rw [eval_cases, eval_cases]; exact hr
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, h, _, _ => by
    simp only [pair_cases] at h; exact (G.not_none h).elim
  | .MatchCase _ _ _ :: _, [], _, _, _, _, _, _, _, _, _, _, h, _, _ => by
    simp only [pair_cases] at h; exact (G.not_none h).elim
  | .MatchCase p g r0 :: cs, .MatchCase q g2 s0 :: ds, rho, v1, v2, ta, tb, v, w, r, r', hS, h, hv,
      hr => by
    simp only [pair_cases, G.join_iff] at h
    obtain ⟨hp, hg, ⟨xs, hx, hxs⟩, hcs⟩ := h
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hS
    rw [eval_cases, eval_cases]
    rr_step' (match_all hR hpred S ih (sizeOf p + 1) p (by omega) (by omega) q rho v1 v2 ta tb v w
      hp hv) with m m' hm
    rcases m with _ | bs <;> rcases m' with _ | bs' <;> simp only [MR] at hm
    · exact eval_cases_rr S ih cs ds rho v1 v2 ta tb v w r r' (by omega) hcs hv hr
    · dsimp only
      have hin : G (binder_pairs p q rho) (append_env bs v1) (append_env bs' v2)
          (pair_expr ta tb (binder_pairs p q rho) r0 s0) := ⟨xs, hx, hm rho xs v1 v2 hxs⟩
      cases g <;> cases g2 <;> simp only [pair_guard] at hg
      · exact ih r0 (by omega) s0 _ _ _ ta tb hin
      · exact (G.not_none hg).elim
      · exact (G.not_none hg).elim
      · rename_i e1 e2
        simp only [Option.some.sizeOf_spec] at hS
        obtain ⟨ys, hy, hys⟩ := hg
        dsimp only
        rr_step (eqv_bool (ih e1 (by omega) e2 _ _ _ ta tb ⟨ys, hy, hm rho ys v1 v2 hys⟩))
          with b hb
        subst hb
        split
        · exact ih r0 (by omega) s0 _ _ _ ta tb hin
        · exact eval_cases_rr S ih cs ds rho v1 v2 ta tb v w r r' (by omega) hcs hv hr

set_option maxHeartbeats 8000000 in
/-- Evaluation with the fuel `n` gives related results to matching expressions, given that it does
with the fuel `n - 1`. -/
theorem eval_step : ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
    (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
    RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f) := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ (f : Expr) (rho : List IdPair)
      (v1 v2 : List Binding) (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs f rho v1 v2 ta tb h
    cases e <;> (try simp at hs) <;> unfold pair_expr at h
    case Variable x =>
      eqv_pre
      obtain ⟨ps, hq, hrel⟩ := h
      exact (eqr_iff _ _).1 (hrel.lookup hq)
    case Let x value body =>
      eqv_pre
      rr_step ih_sub with w hw
      exact ih _ (by omega) _ _ _ _ _ _ (G.cons (by assumption) _ _ hw)
    case Application callee args =>
      eqv_pre
      rr_step ih_sub with g hg
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact apply_rr hpred hg hws
    case Lambda ps b =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      rw [eval, eval]
      exact closure_ev h
    case Forall ps b => prop_case
    case PropAnd es => prop_case
    case PropOr es => prop_case
    case PropImplies a b => prop_case
    case PropNot a => prop_case
    case PropEquals a b => prop_case
    case PropIf a b c => prop_case
    case ExtEquals a b => prop_case
    case ExtElementOfSet a b => prop_case
    case ExtSubsetOf a b => prop_case
    case UninterpretedCall g tps args =>
      eqv_pre
      rr_step' (eqv_list _ _ ih_list (by assumption)) with vs ws hws
      obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
      simp only [env_types, resolve_all_eq hR hpt]
      split
      · exact trivial
      · cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i i _
            cases i with
            | Interpretation nm us params _ _ body =>
              dsimp only
              have hvl := values_length hws
              rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
              · rw [hb, hb']
                obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                exact hpred (by omega) body body [] _ _ _ _
                  ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩
              · omega
              · omega
              · rw [hb, hb']; exact trivial
          · exact trivial
          · exact trivial
    case FunctionInvocation g tps args =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
      exact call_rr hpred _ hpt hws
    case ADT c tps args =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
      exact construct_rr hpred hR _ hpt _ _ hws
    case IsConstructor a c =>
      eqv_pre
      rr_step ih_sub with w hw
      apply eqv_elim _ _ hw <;> intros <;> exact RR.refl_ev _
    case ADTSelector a sel =>
      eqv_pre
      rr_step ih_sub with w hw
      apply eqv_elim _ _ hw
      case adt =>
        intro c tps vs ws hvs
        cases P with
        | Program fs cs ss is eq _ =>
          dsimp only
          split
          · rename_i k _
            cases k
            exact select_field_rr _ _ _ _ hvs
          · exact trivial
          · exact trivial
      all_goals (intros; exact RR.refl_ev _)
    case Equals a b =>
      eqv_pre
      rr_step ih_sub with a' ha
      rr_step ih_sub with b' hb
      rw [value_eq_eq hR ha hb]
      exact RR.refl_ev _
    case Tuple es =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact ev_tuple hws
    case TupleSelect t i =>
      eqv_pre
      rr_step ih_sub with w hw
      apply eqv_elim _ _ hw
      case tuple => intro vs ws hvs; exact nth_rr _ _ _ hvs
      all_goals (intros; exact RR.refl_ev _)
    case FiniteSet es base =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      rr_step (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws) with zs hz
      obtain ⟨_, hpb⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ base _))
      exact ev_set' (resolve_eq hR hpb) hz
    case SetAdd a b =>
      eqv_pre
      rr_step (eqv_set ih_sub) with s' hs'
      rr_step ih_sub with w hw
      rr_step (set_insert_rr hR (set_elems_ev hs') hw) with zs hz
      exact set_with_ev hs' hz
    case ElementOfSet a b =>
      eqv_pre
      rr_step ih_sub with w hw
      rr_step (eqv_set ih_sub) with s' hs'
      rw [set_contains_eq hR (set_elems_ev hs') hw]
      exact RR.refl_ev _
    case SubsetOf a b =>
      eqv_pre
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
      exact RR.refl_ev _
    case SetIntersection a b =>
      eqv_pre
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1)) with zs hz
      exact set_with_ev h1 hz
    case SetDifference a b =>
      eqv_pre
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1)) with zs hz
      exact set_with_ev h1 hz
    case SetUnion a b =>
      eqv_pre
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)) with zs hz
      exact set_with_ev h1 hz
    case FiniteBag es base =>
      eqv_pre
      rr_step (eqv_bag_entries hR _ _ _ _ ih_pairs (by assumption)
        (show EB [] [] from bag_nil)) with zs hz
      obtain ⟨_, hpb⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ base _))
      exact ev_bag' (resolve_eq hR hpb) hz
    case BagAdd a b =>
      eqv_pre
      rr_step (eqv_bag ih_sub) with s' hs'
      rr_step ih_sub with w hw
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      split
      rotate_left
      · exact trivial
      · exact trivial
      rr_step (bag_set_rr hR _ (bag_entries_eb hs') hw) with zs hz
      exact bag_with_ev hs' hz
    case MultiplicityInBag a b =>
      eqv_pre
      rr_step ih_sub with w hw
      rr_step (eqv_bag ih_sub) with s' hs'
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      exact RR.refl_ev _
    case BagIntersection a b =>
      eqv_pre
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _ (show EB [] [] from bag_nil)
        (bag_entries_eb h1)) with zs hz
      exact bag_with_ev h1 hz
    case BagDifference a b =>
      eqv_pre
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _ (show EB [] [] from bag_nil)
        (bag_entries_eb h1)) with zs hz
      exact bag_with_ev h1 hz
    case BagUnion a b =>
      eqv_pre
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)) with zs hz
      exact bag_with_ev h1 hz
    case FiniteMap es d kt vt =>
      eqv_pre
      rr_step (eqv_map_entries hR _ _ _ _ ih_pairs (by assumption)
        (show EM [] [] from map_nil)) with zs hz
      rr_step ih_sub with d' hd
      obtain ⟨_, hpk⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ kt _))
      obtain ⟨_, hpv⟩ := G.some (by assumption : G _ _ _ (pair_type ta tb _ vt _))
      exact ev_map' (resolve_eq hR hpk) (resolve_eq hR hpv) hz hd
    case MapApply m k =>
      eqv_pre
      rr_step ih_sub with m' hm
      rr_step ih_sub with k' hk
      apply eqv_elim _ _ hm
      case scalar => scalar_stuck
      case map => intro kt vt kt2 vt2 xs ys d e _ _ hxs hde; exact map_get_rr hR hxs hk hde
      all_goals (intros; exact trivial)
    case MapUpdated m k v =>
      eqv_pre
      rr_step ih_sub with m' hm
      rr_step ih_sub with k' hk
      rr_step ih_sub with v' hv
      apply eqv_elim _ _ hm
      case scalar => scalar_stuck
      case map =>
        intro kt vt kt2 vt2 xs ys d e hkt hvt hxs hde
        dsimp only
        rr_step (map_put_rr hR hxs hk hv) with zs hz
        exact ev_map' hkt hvt hz hde
      all_goals (intros; exact trivial)
    case MapMerge mask m1 m2 =>
      eqv_pre
      rr_step (eqv_set ih_sub) with ks' hks
      rr_step ih_sub with m1' hm1
      rr_step ih_sub with m2' hm2
      apply eqv_elim _ _ hm1
      case scalar => scalar_stuck
      case map =>
        intro kt vt kt' vt' xs ys d e _ _ hxs hde
        apply eqv_elim _ _ hm2
        case scalar => scalar_stuck
        case map =>
          intro kt2 vt2 kt2' vt2' xs2 ys2 d2 e2 hkt2 hvt2 hxs2 hde2
          dsimp only
          rr_step (map_without_rr hR (set_elems_ev hks) _ _ hxs2) with rest hrest
          rr_step (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks)) with zs hz
          exact ev_map' hkt2 hvt2 hz hde2
        all_goals (intros; exact trivial)
      all_goals (intros; exact trivial)
    case FPFMA rm e1 e2 e3 =>
      eqv_pre
      rr_step (eqv_rm ih_sub) with m' hm
      subst hm
      rr_step' ih_sub with a a' ha
      rr_step' ih_sub with b b' hb
      rr_step' ih_sub with c c' hc
      by_scalar ha a a'
      by_scalar hb b b'
      by_scalar hc c c'
      exact RR.refl_ev _
    case Choose res tps args tpe pred =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      rename_i res2 tps2 args2 tpe2 pred2
      simp only [G.join_iff, G.pairs_if, decide_eq_true_eq] at h
      obtain ⟨⟨rfl, -⟩, htps, hargs, htpe, hpr⟩ := h
      rw [eval, eval]
      rr_step' (eqv_list _ _ ih_list hargs) with vs ws hws
      obtain ⟨_, hpt⟩ := G.some htps
      simp only [env_types, resolve_all_eq hR hpt]
      split
      · exact trivial
      · cases P with
        | Program fs cs ss is eq ft =>
          dsimp only
          split
          · rename_i i _
            cases i with
            | Interpretation nm us params _ _ body =>
              dsimp only
              have hvl := values_length hws
              rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
                rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
              · rw [hb, hb']
                dsimp only
                obtain ⟨ps, hps, hd⟩ := refl_expr (TEq.self []) Diag.nil body
                rr_step' (hpred (by omega) body body [] _ _ _ _
                  ⟨ps, hps, Rel.same hd (same_binds params vs ws bs bs' hb hb' hws)⟩) with u w hw
                simp only [env_bind]
                rr_step (eqv_bool (ih _ (by omega) _ _ _ _ _ _ (G.cons hpr _ _ hw))) with b hb2
                subst hb2
                split
                · exact hw
                · exact trivial
              · omega
              · omega
              · rw [hb, hb']; exact trivial
          · exact trivial
          · exact trivial
    case Ensuring body res post =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      rw [G.join_iff] at h
      obtain ⟨hb1, hp1⟩ := h
      rw [eval, eval]
      rr_step (ih _ (by omega) _ _ _ _ _ _ hb1) with w hw
      simp only [env_bind]
      rr_step (eqv_bool (ih _ (by omega) _ _ _ _ _ _ (G.cons hp1 _ _ hw))) with b hb
      subst hb
      split
      · exact hw
      · exact trivial
    case MatchExpr scr cases =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      rw [G.join_iff] at h
      obtain ⟨hs1, hc⟩ := h
      rw [eval, eval]
      rr_step (ih _ (by omega) _ _ _ _ _ _ hs1) with w hw
      exact eval_cases_rr hR hpred s ih _ _ _ _ _ _ _ _ _ _ _ (by omega) hc hw trivial
    case Passes i o cases =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      simp only [G.join_iff] at h
      obtain ⟨hi, ho, hc⟩ := h
      rw [eval, eval]
      rr_step (ih _ (by omega) _ _ _ _ _ _ ho) with o' ho'
      rr_step (ih _ (by omega) _ _ _ _ _ _ hi) with w hw
      rr_step (eval_cases_rr hR hpred s ih _ _ _ _ _ _ _ _ _ (.Ok _) (.Ok o') (by omega) hc hw ho')
        with r' hr
      rw [value_eq_eq hR ho' hr]
      exact RR.refl_ev _
    case JVMDivision a b =>
      eqv_pre
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      simp only [zero_divisor_eq hy]
      split
      · exact trivial
      rcases eqv_scalar_or hx with rfl | ⟨h1, h2⟩
      · cases x
        case IntV i => by_scalar hy y y'; exact RR.refl_ev _
        all_goals exact div_rr (eqv_refl _) hy
      · cases x <;> simp [scalar] at h1 <;> cases x' <;> simp [scalar] at h2 <;> exact div_rr hx hy
    case JVMRemainder a b =>
      eqv_pre
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      simp only [zero_divisor_eq hy]
      split
      · exact trivial
      rcases eqv_scalar_or hx with rfl | ⟨h1, h2⟩
      · cases x
        case IntV i => by_scalar hy y y'; exact RR.refl_ev _
        all_goals exact rem_rr (eqv_refl _) hy
      · cases x <;> simp [scalar] at h1 <;> cases x' <;> simp [scalar] at h2 <;> exact rem_rr hx hy
    case JVMShiftLeft a b =>
      eqv_pre
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case JVMAShiftRight a b =>
      eqv_pre
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case JVMLShiftRight a b =>
      eqv_pre
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case FiniteArray es =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact ev_array hws
    case LargeArray es d sz =>
      split at h
      rotate_left
      · exact (G.not_none h).elim
      simp only [G.join_iff] at h
      obtain ⟨hes, hd, hsz⟩ := h
      rw [eval, eval]
      rr_step (eqv_entries _ _ (fun i a hm f hG => ih a (by
        have := List.sizeOf_lt_of_mem hm
        simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this
        omega) f _ _ _ _ _ hG) hes) with fs hfs
      rr_step (ih _ (by omega) _ _ _ _ _ _ hd) with d' hd'
      rr_step (eqv_index (ih _ (by omega) _ _ _ _ _ _ hsz)) with k hk
      subst hk
      split
      · exact trivial
      · exact ev_array (array_fill_ev hd' hfs _ _ _ (Nat.le_refl _))
    case ArraySelect a i =>
      eqv_pre
      rr_step (eqv_array ih_sub) with ws hws
      rr_step (eqv_index ih_sub) with k hk
      subst hk
      exact array_get_rr _ _ _ hws
    case ArrayUpdated a i v =>
      eqv_pre
      rr_step (eqv_array ih_sub) with ws hws
      rr_step (eqv_index ih_sub) with k hk
      subst hk
      rr_step ih_sub with v' hv
      rr_step (array_set_rr hv _ _ _ hws) with zs hz
      exact ev_array hz
    case ArrayLength a =>
      eqv_pre
      rr_step (eqv_array ih_sub) with ws hws
      rw [values_length_eq hws]
      exact RR.refl_ev _
    case Max es =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact int_max_rr _ _ hws
    case SizedADT c tps args sz =>
      eqv_pre
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      rr_step ih_sub with m hm
      obtain ⟨_, hpt⟩ := G.some (by assumption : G _ _ _ (pair_types ta tb _ tps _))
      exact construct_rr hpred hR _ hpt _ _ hws
    case PropAssume p b =>
      eqv_pre
      split
      · next hg =>
        rename_i hgp hgb
        obtain ⟨e1, e2⟩ := hR.guard P rho v1 v2 ta tb _ _ hgp
        simp only [e1, e2]
        split
        · exact ih_sub
        · split <;> exact trivial
      · exact ih_sub
    all_goals (eqv_pre; eqv_auto)

end

theorem eval_respects_k {O : Oracle} {P : Program} {gd : Bool} (hR : O.Respects) : ∀ (k : Nat) (n : Int),
    n.toNat ≤ k → ∀ (e f : Expr) (rho : List IdPair) (v1 v2 : List Binding)
      (ta tb : List TypeBinding), G rho v1 v2 (pair_expr ta tb rho e f) →
      RR EV (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f)
  | 0, _, _ => eval_step hR fun h => absurd h (by omega)
  | k + 1, n, _ => eval_step hR fun _ => eval_respects_k hR k (n - 1) (by omega)

/-- Evaluation gives equivalent results to two expressions that match, in environments that give
equivalent values to the variables that the match pairs, where the oracle answers alike on
equivalent values. -/
theorem eval_respects {O : Oracle} {P : Program} {gd : Bool} (hR : O.Respects) (n : Int) {e f : Expr}
    {rho ps : List IdPair} {v1 v2 : List Binding} (ta tb : List TypeBinding)
    (hm : pair_expr ta tb rho e f = some ps) (hrel : Rel rho ps v1 v2) :
    equiv_result (eval O P gd n (.Env ta v1) e) (eval O P gd n (.Env tb v2) f) = true :=
  (eqr_iff _ _).2 (eval_respects_k hR _ n (Nat.le_refl _) e f rho v1 v2 ta tb ⟨ps, hm, hrel⟩)

/-- Equivalent closures have equivalent results on equivalent arguments. -/
theorem apply_respects {O : Oracle} {P : Program} {gd : Bool} (hR : O.Respects) (n : Int) {f g : Value}
    {vs ws : List Value} (hf : equiv_value f g = true) (hv : equiv_values vs ws = true) :
    equiv_result (apply O P gd n f vs) (apply O P gd n g ws) = true :=
  (eqr_iff _ _).2 (apply_rr (fun _ => eval_respects_k hR _ (n - 1) (Nat.le_refl _)) hf hv)

/-- A function has equivalent results on equivalent arguments. -/
theorem call_respects {O : Oracle} {P : Program} {gd : Bool} (hR : O.Respects) (n : Int) (f : Id)
    (tps : List Ty) (tenv : List TypeBinding) {vs ws : List Value}
    (hv : equiv_values vs ws = true) :
    equiv_result (call O P gd n f tps tenv vs) (call O P gd n f tps tenv ws) = true := by
  obtain ⟨ps, hps, -⟩ := refl_types tps [] Diag.nil fun t _ rho hd => refl_type (TEq.self tenv) hd t
  exact (eqr_iff _ _).2 (call_rr (fun _ => eval_respects_k hR _ (n - 1) (Nat.le_refl _)) f hps hv)

/-- A function has equivalent results on equivalent arguments, at matching type arguments. -/
theorem call_respects' {O : Oracle} {P : Program} {gd : Bool} (hR : O.Respects) (n : Int) (f : Id)
    {tps1 tps2 : List Ty} {tenv1 tenv2 : List TypeBinding} {rho ps : List IdPair}
    (ht : pair_types tenv1 tenv2 rho tps1 tps2 = some ps) {vs ws : List Value}
    (hv : equiv_values vs ws = true) :
    equiv_result (call O P gd n f tps1 tenv1 vs) (call O P gd n f tps2 tenv2 ws) = true :=
  (eqr_iff _ _).2 (call_rr (fun _ => eval_respects_k hR _ (n - 1) (Nat.le_refl _)) f ht hv)

end Stainless.Equivalent
