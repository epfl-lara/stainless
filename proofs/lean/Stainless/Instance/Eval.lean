/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Operators
import Stainless.Instance.Resolve

/-!
# The same up to type instantiation: evaluation

Evaluation gives results that are the same up to type instantiation to two expressions that are,
in environments that give such values to the variables in scope (`eval_instance`), and so do the
application of two such closures to such arguments, and the call of a function at type arguments
that are the same up to type instantiation.

The program has no interpretation of an uninterpreted function (`NoModel`): the semantics looks
one up at the resolved type arguments, refinements included, which type instantiation doesn't
preserve.
-/

namespace Stainless.Instance
open Stainless.Semantics
open Stainless.Equivalent (RR scalar lookup_not_oof lookup_size bind_cases append_env_assoc)

/-- The program interprets no uninterpreted function. -/
def NoModel : Program → Prop
  | .Program _ _ _ is _ _ => is = []

theorem append_env_nil : ∀ bs : List Binding, append_env bs [] = bs
  | [] => rfl
  | b :: bs => by simp [append_env, append_env_nil bs]

/-- Two lists that bind the same variables to values that are the same up to type instantiation
are environments that are so on all variables. -/
theorem VRT.same {ids : List Id} {vs ws : List Value} {bs bs' : List Binding} (hv : EVTs vs ws)
    (h1 : bind_all ids vs = .Ok bs) (h2 : bind_all ids ws = .Ok bs') : VRT Scope.all bs bs' := by
  have := (VRT.nil Scope.all).binds ids hv h1 h2
  rw [append_env_nil, append_env_nil] at this
  exact this.mono fun x hx => .inr hx

/-! ### Evaluation to a value of a shape -/

section
variable {O : Oracle} {P : Program} {n : Int}

/-- Two values that are the same up to type instantiation are the same, or the goal is about a
function that is stuck on values that hold other values. -/
macro "by_scalar " hw:ident v:ident w:ident : tactic => `(tactic| (
  rcases eqv_scalar_or $hw with hvw | ⟨h1, h2⟩
  rotate_left
  · cases $v:ident <;> simp [scalar] at h1 <;> cases $w:ident <;> simp [scalar] at h2 <;>
      repeat' (first | exact trivial | split)
  subst hvw))

theorem eqv_bool {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR Eq (eval_bool O P n E a) (eval_bool O P n E' a') := by
  rw [eval_bool, eval_bool]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_int {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR Eq (eval_int O P n E a) (eval_int O P n E' a') := by
  rw [eval_int, eval_int]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_rm {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR Eq (eval_rm O P n E a) (eval_rm O P n E' a') := by
  rw [eval_rm, eval_rm]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_string {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR Eq (eval_string O P n E a) (eval_string O P n E' a') := by
  rw [eval_string, eval_string]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_index {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR Eq (eval_index O P n E a) (eval_index O P n E' a') := by
  rw [eval_index, eval_index]
  rr_step' h with v w hw
  by_scalar hw v w
  exact RR.refl (fun _ => rfl) _

theorem eqv_set {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR EV (eval_set O P n E a) (eval_set O P n E' a') := by
  rw [eval_set, eval_set]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl_ev _
    | exact ev_set ‹_›

theorem eqv_bag {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR EV (eval_bag O P n E a) (eval_bag O P n E' a') := by
  rw [eval_bag, eval_bag]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl_ev _
    | exact ev_bag ‹_›

theorem eqv_array {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR EVs (eval_array O P n E a) (eval_array O P n E' a') := by
  rw [eval_array, eval_array]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl values_refl' _
    | assumption
    | exact trivial

/-! ### Evaluation of lists -/

variable {S : Scope} {tys₁ tys₂ : List TypeBinding} {v1 v2 : List Binding}

theorem eqv_list : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, ER S tys₁ e tys₂ f →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)) →
    ERs S tys₁ es tys₂ fs →
    RR EVs (eval_list O P n (.Env tys₁ v1) es) (eval_list O P n (.Env tys₂ v2) fs)
  | _, _, _, .nil => by rw [eval_list, eval_list]; simp [RR, EVs]
  | _, _, ih, .cons h1 h2 => by
    rw [eval_list, eval_list]
    rr_step (ih _ List.mem_cons_self _ h1) with w hw
    rr_step (eqv_list _ _ (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h2) with ws hws
    simp [RR, EVs, show evt _ w = true from hw, show evts _ ws = true from hws]

theorem eqv_and : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, ER S tys₁ e tys₂ f →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)) →
    ERs S tys₁ es tys₂ fs →
    RR EV (eval_and O P n (.Env tys₁ v1) es) (eval_and O P n (.Env tys₂ v2) fs)
  | _, _, _, .nil => by rw [eval_and, eval_and]; exact RR.refl_ev _
  | _, _, ih, .cons h1 h2 => by
    rw [eval_and, eval_and]
    rr_step (eqv_bool (ih _ List.mem_cons_self _ h1)) with b' hb
    subst hb
    split
    · exact eqv_and _ _ (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h2
    · exact RR.refl_ev _

theorem eqv_or : ∀ (es fs : List Expr),
    (∀ e ∈ es, ∀ f, ER S tys₁ e tys₂ f →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)) →
    ERs S tys₁ es tys₂ fs →
    RR EV (eval_or O P n (.Env tys₁ v1) es) (eval_or O P n (.Env tys₂ v2) fs)
  | _, _, _, .nil => by rw [eval_or, eval_or]; exact RR.refl_ev _
  | _, _, ih, .cons h1 h2 => by
    rw [eval_or, eval_or]
    rr_step (eqv_bool (ih _ List.mem_cons_self _ h1)) with b' hb
    subst hb
    split
    · exact RR.refl_ev _
    · exact eqv_or _ _ (fun a ha => ih a (List.mem_cons_of_mem _ ha)) h2

theorem eqv_bag_entries (hR : RespectsInstances O) :
    ∀ (es fs : List ExprPair) (acc acc' : List BagEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, ER S tys₁ a tys₂ f →
        RR EV (eval O P n (.Env tys₁ v1) a) (eval O P n (.Env tys₂ v2) f)) ∧
      (∀ f, ER S tys₁ b tys₂ f →
        RR EV (eval O P n (.Env tys₁ v1) b) (eval O P n (.Env tys₂ v2) f))) →
    EPs S tys₁ es tys₂ fs → EB acc acc' →
    RR EB (eval_bag_entries O P n (.Env tys₁ v1) acc es)
      (eval_bag_entries O P n (.Env tys₂ v2) acc' fs)
  | _, _, _, _, _, .nil, ha => by rw [eval_bag_entries, eval_bag_entries]; exact ha
  | _, _, acc, acc', ih, .cons hk hc hr, ha => by
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := ih _ _ List.mem_cons_self
    rr_step (h1.1 _ hk) with w hw
    rr_step (eqv_int (h1.2 _ hc)) with m hm
    subst hm
    rr_step (bag_set_rr hR _ ha hw) with acc2 h2
    exact eqv_bag_entries hR _ _ _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) hr h2

theorem eqv_map_entries (hR : RespectsInstances O) :
    ∀ (es fs : List ExprPair) (acc acc' : List MapEntry),
    (∀ a b, ExprPair.ExprPair a b ∈ es →
      (∀ f, ER S tys₁ a tys₂ f →
        RR EV (eval O P n (.Env tys₁ v1) a) (eval O P n (.Env tys₂ v2) f)) ∧
      (∀ f, ER S tys₁ b tys₂ f →
        RR EV (eval O P n (.Env tys₁ v1) b) (eval O P n (.Env tys₂ v2) f))) →
    EPs S tys₁ es tys₂ fs → EM acc acc' →
    RR EM (eval_map_entries O P n (.Env tys₁ v1) acc es)
      (eval_map_entries O P n (.Env tys₂ v2) acc' fs)
  | _, _, _, _, _, .nil, ha => by rw [eval_map_entries, eval_map_entries]; exact ha
  | _, _, acc, acc', ih, .cons hk hc hr, ha => by
    rw [eval_map_entries, eval_map_entries]
    have h1 := ih _ _ List.mem_cons_self
    rr_step (h1.1 _ hk) with w hw
    rr_step (h1.2 _ hc) with w' hw'
    rr_step (map_put_rr hR ha hw hw') with acc2 h2
    exact eqv_map_entries hR _ _ _ _ (fun a b hm => ih a b (List.mem_cons_of_mem _ hm)) hr h2

theorem eqv_entries : ∀ (es fs : List ArrayEntry),
    (∀ i e, ArrayEntry.ArrayEntry i e ∈ es → ∀ f, ER S tys₁ e tys₂ f →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)) →
    AEs S tys₁ es tys₂ fs →
    RR EE (eval_entries O P n (.Env tys₁ v1) es) (eval_entries O P n (.Env tys₂ v2) fs)
  | _, _, _, .nil => by rw [eval_entries, eval_entries]; exact trivial
  | _, _, ih, .cons he hes => by
    rw [eval_entries, eval_entries]
    rr_step (ih _ _ List.mem_cons_self _ he) with w hw
    rr_step (eqv_entries _ _ (fun i a ha => ih i a (List.mem_cons_of_mem _ ha)) hes) with ws hws
    exact ⟨rfl, hw, hws⟩

end

/-! ### Applications, calls and constructors -/

section
variable {O : Oracle} {P : Program} {n : Int} (hO : O.Sound)
  (hpred : 0 < n → ∀ (e f : Expr) (S : Scope) (tys₁ tys₂ : List TypeBinding)
    (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P (n - 1) (.Env tys₁ v1) e) (eval O P (n - 1) (.Env tys₂ v2) f))
include hpred

theorem apply_rr {f g : Value} {vs ws : List Value} (hf : EV f g) (hv : EVs vs ws) :
    RR EV (apply O P n f vs) (apply O P n g ws) := by
  apply eqv_elim _ _ hf
  case scalar => intro v hs; cases v <;> simp [scalar] at hs <;> (unfold apply; exact trivial)
  case closure =>
    intro S ps qs b c tys₁ tys₂ vars₁ vars₂ hp hb hc
    unfold apply
    split
    · exact trivial
    · rename_i hn
      have hids := hp.ids
      have hvl := (evs_iff.1 hv).length
      rcases bind_cases (param_ids ps) vs with ⟨bs, hb1, hl⟩ | ⟨hb1, hl⟩ <;>
        rcases bind_cases (param_ids qs) ws with ⟨bs', hb2, hl'⟩ | ⟨hb2, hl'⟩
      · rw [hb1, hb2]
        exact hpred (by omega) b c _ _ _ _ _ hb
          (hc.binds (param_ids ps) (evs_iff.1 hv) hb1 (hids ▸ hb2))
      · rw [hids] at hl; omega
      · rw [hids] at hl; omega
      · rw [hb1, hb2]; exact trivial
  all_goals (intros; unfold apply; exact trivial)

theorem call_rr (f : Id) {tps₁ tps₂ : List Ty} {tenv₁ tenv₂ : List TypeBinding}
    (ht : TRs Scope.all tenv₁ tps₁ tenv₂ tps₂) {vs ws : List Value} (hv : EVs vs ws) :
    RR EV (call O P n f tps₁ tenv₁ vs) (call O P n f tps₂ tenv₂ ws) := by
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
        | FunDef nm tparams params body =>
          dsimp only
          have hvl := (evs_iff.1 hv).length
          rcases bind_cases params vs with ⟨bs, hb, hl⟩ | ⟨hb, hl⟩ <;>
            rcases bind_cases params ws with ⟨bs', hb', hl'⟩ | ⟨hb', hl'⟩
          · rw [hb, hb']
            exact hpred (by omega) body body Scope.all _ _ _ _
              (er_refl (ter_bind tparams ht) body fun _ => trivial)
              (VRT.same (evs_iff.1 hv) hb hb')
          · omega
          · omega
          · rw [hb, hb']; exact trivial
      · exact trivial
      · exact trivial

include hO in
theorem construct_rr (c : Id) {tps₁ tps₂ : List Ty} {tys₁ tys₂ : List TypeBinding}
    (ht : TRs Scope.all tys₁ tps₁ tys₂ tps₂) (v1 v2 : List Binding) {vs ws : List Value}
    (hv : EVs vs ws) :
    RR EV (construct O P n (.Env tys₁ v1) c tps₁ vs) (construct O P n (.Env tys₂ v2) c tps₂ ws) := by
  unfold construct
  cases P with
  | Program fs cs ss is eq _ =>
    simp only [env_types]
    rw [trs_resolve hO ht]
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

end Stainless.Instance
