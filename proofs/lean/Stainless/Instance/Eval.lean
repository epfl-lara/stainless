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
open Stainless.Equivalent (RR scalar lookup_not_oof lookup_size bind_cases pair_size)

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
    | exact ev_set ‹_› ‹_›

theorem eqv_bag {E E' : Env} {a a' : Expr} (h : RR EV (eval O P n E a) (eval O P n E' a')) :
    RR EV (eval_bag O P n E a) (eval_bag O P n E' a') := by
  rw [eval_bag, eval_bag]
  rr_step h with w hw
  apply eqv_elim _ _ hw <;> intros <;> first
    | exact RR.refl_ev _
    | exact ev_bag ‹_› ‹_›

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
        obtain ⟨w₁, w₂, hw, ha₁, ha₂⟩ := hc
        simp only
        rw [ha₁.lambda_body hb1, ha₂.lambda_body hb2]
        exact hpred (by omega) b c _ _ _ _ _ hb
          (hw.binds (param_ids ps) (evs_iff.1 hv) hb1 (hids ▸ hb2))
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

/-! ### Pattern matching -/

theorem Scope.binds_append {S : Scope} {xs ys : List Id} {x : Id} (h : S.binds (xs ++ ys) x) :
    (S.binds ys).binds xs x := by
  rcases h with h | h
  · exact (List.mem_append.1 h).imp id .inl
  · exact .inr (.inr h)

/-- The bindings that two matches give: none for both, or bindings that extend environments that
are the same up to type instantiation to ones that are so on the variables `ids` too. -/
def MR (ids : List Id) : Option (List Binding) → Option (List Binding) → Prop
  | none, none => True
  | some bs, some bs' => ∀ (S : Scope) (u1 u2 : List Binding), VRT S u1 u2 →
      VRT (S.binds ids) (append_env bs u1) (append_env bs' u2)
  | _, _ => False

theorem vrt_binder (b : Option Id) {v w : Value} (hv : EV v w) {S : Scope} {ids : List Id}
    {u1 u2 bs bs' : List Binding} (h : VRT (S.binds ids) (append_env bs u1) (append_env bs' u2)) :
    VRT (S.binds (obinder b ++ ids)) (append_env (bind_binder b v bs) u1)
      (append_env (bind_binder b w bs') u2) := by
  cases b with
  | none => simpa [obinder, bind_binder] using h
  | some x =>
    simp only [obinder, bind_binder, append_env]
    exact (h.bind x (ev_iff.1 hv)).mono fun y hy => by
      rcases hy with hy | hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl rfl
        · exact .inr (.inl (by simpa using hy))
      · exact .inr (.inr hy)

theorem MR.add (b : Option Id) {v w : Value} (hv : EV v w) {ids : List Id}
    {m m' : Option (List Binding)} (h : MR ids m m') :
    MR (obinder b ++ ids) (add_binder b v m) (add_binder b w m') := by
  cases m <;> cases m' <;> simp only [MR, add_binder] at h ⊢
  intro S u1 u2 hr
  exact vrt_binder b hv (h S u1 u2 hr)

theorem MR.single (b : Option Id) {v w : Value} (hv : EV v w) :
    MR (obinder b) (some (bind_binder b v [])) (some (bind_binder b w [])) := by
  intro S u1 u2 hr
  have := vrt_binder b hv (S := S) (ids := []) (bs := []) (bs' := []) (u1 := u1) (u2 := u2)
    (by simpa [append_env] using hr.mono fun x hx => hx.resolve_left (by simp))
  simpa using this

theorem patterns_length_eq : ∀ {S : Scope} {tys₁ tys₂ : List TypeBinding} {ps qs : List Pattern},
    PTs S tys₁ ps tys₂ qs → patterns_length ps = patterns_length qs
  | _, _, _, _, _, .nil => rfl
  | _, _, _, _, _, .cons _ h => by simp [patterns_length, patterns_length_eq h]

section
variable {O : Oracle} {P : Program} {n : Int} (hO : O.Sound) (hR : RespectsInstances O)
  (hpred : 0 < n → ∀ (e f : Expr) (S : Scope) (tys₁ tys₂ : List TypeBinding)
    (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P (n - 1) (.Env tys₁ v1) e) (eval O P (n - 1) (.Env tys₂ v2) f))
  (Sz : Nat) (ih : ∀ e : Expr, sizeOf e < Sz → ∀ (f : Expr) (S : Scope)
    (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f))
include hR hpred ih

/-- What `match_all` proves of a pattern. -/
def MatchP (O : Oracle) (P : Program) (n : Int) (p : Pattern) : Prop :=
  ∀ q S tys₁ tys₂ v1 v2 v w, PT S tys₁ p tys₂ q → VRT S v1 v2 → EV v w →
    RR (MR (pbinders p)) (match_pattern O P n (.Env tys₁ v1) v p)
      (match_pattern O P n (.Env tys₂ v2) w q)

omit hR hpred ih in
theorem match_patterns_rr : ∀ (ps : List Pattern), (∀ p ∈ ps, MatchP O P n p) →
    ∀ (qs : List Pattern) (S : Scope) (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding)
      (vs ws : List Value), PTs S tys₁ ps tys₂ qs → VRT S v1 v2 → EVs vs ws →
    RR (MR (pbinders_all ps)) (match_patterns O P n (.Env tys₁ v1) vs ps)
      (match_patterns O P n (.Env tys₂ v2) ws qs)
  | [], _, _, _, _, _, _, _, [], [], .nil, _, _ => by
    rw [match_patterns, match_patterns]
    simp only [RR, MR]; intro S u1 u2 hr
    simp only [append_env, pbinders_all]
    exact hr.mono fun x hx => hx.resolve_left (by simp)
  | [], _, _, _, _, _, _, _, [], _ :: _, .nil, _, hv => by simp [EVs] at hv
  | [], _, _, _, _, _, _, _, _ :: _, [], .nil, _, hv => by simp [EVs] at hv
  | [], _, _, _, _, _, _, _, _ :: _, _ :: _, .nil, _, _ => by
    unfold match_patterns; exact trivial
  | p :: ps, hp, _, S, tys₁, tys₂, v1, v2, vs, ws, .cons h1 h2, hr, hv => by
    cases vs <;> cases ws <;> simp [EVs] at hv
    · rw [match_patterns, match_patterns]; exact trivial
    · rename_i v vs w ws
      rw [match_patterns, match_patterns]
      try dsimp only
      rr_step' (hp p List.mem_cons_self _ S tys₁ tys₂ v1 v2 v w h1 hr hv.1) with m m' hm
      cases m <;> cases m' <;> simp only [MR] at hm
      · exact trivial
      · rename_i bs bs'
        dsimp only
        rr_step' (match_patterns_rr ps (fun a ha => hp a (List.mem_cons_of_mem _ ha)) _ S tys₁
          tys₂ v1 v2 vs ws h2 hr hv.2) with k k' hk
        cases k <;> cases k' <;> simp only [MR] at hk
        · exact trivial
        · rename_i cs cs'
          simp only [RR, MR]
          intro S0 u1 u2 hr0
          rw [append_env_assoc, append_env_assoc]
          simp only [pbinders_all]
          exact (hm _ _ _ (hk S0 u1 u2 hr0)).mono fun x hx => Scope.binds_append hx

omit hR hpred ih in
theorem match_any_rr : ∀ (ps : List Pattern), (∀ p ∈ ps, MatchP O P n p) →
    ∀ (qs : List Pattern) (S : Scope) (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding)
      (v w : Value), PTs S tys₁ ps tys₂ qs → VRT S v1 v2 → EV v w →
    RR Eq (match_any O P n (.Env tys₁ v1) v ps) (match_any O P n (.Env tys₂ v2) w qs)
  | [], _, _, _, _, _, _, _, _, _, .nil, _, _ => by rw [match_any, match_any]; exact rfl
  | p :: ps, hp, _, S, tys₁, tys₂, v1, v2, v, w, .cons h1 h2, hr, hv => by
    rw [match_any, match_any]
    rr_step' (hp p List.mem_cons_self _ S tys₁ tys₂ v1 v2 v w h1 hr hv) with m m' hm
    cases m <;> cases m' <;> simp only [MR] at hm
    · exact match_any_rr ps (fun a ha => hp a (List.mem_cons_of_mem _ ha)) _ S tys₁ tys₂ v1 v2 v w
        h2 hr hv
    · exact rfl

theorem match_all : ∀ (k : Nat) (p : Pattern), sizeOf p < k → sizeOf p < Sz → MatchP O P n p
  | 0, _, hk, _ => absurd hk (by omega)
  | k + 1, p, hk, hS => by
    have hsub : ∀ ps : List Pattern, sizeOf ps < sizeOf p → ∀ a ∈ ps, MatchP O P n a :=
      fun ps hps a ha => match_all k a (by have := List.sizeOf_lt_of_mem ha; omega)
        (by have := List.sizeOf_lt_of_mem ha; omega)
    intro q S tys₁ tys₂ v1 v2 v w h hr hv
    cases h with
    | wildcardPattern_ =>
      unfold match_pattern
      simp only [pbinders]
      exact MR.single _ hv
    | aDTPattern_ hsubs =>
      rename_i b c subs subs2
      unfold match_pattern
      simp only [pbinders]
      apply eqv_elim _ _ hv
      case scalar => intro v hs; cases v <;> simp [scalar] at hs <;> exact trivial
      case adt =>
        intro d tps vs ws hvs
        try dsimp only
        split
        · rr_step' (match_patterns_rr subs (hsub subs (by simp; omega)) subs2 S tys₁ tys₂ v1 v2
            vs ws hsubs hr hvs) with m m' hm
          exact MR.add _ (ev_adt hvs) hm
        · exact trivial
      all_goals (intros; exact trivial)
    | tuplePattern_ hsubs =>
      rename_i b subs subs2
      unfold match_pattern
      simp only [pbinders]
      apply eqv_elim _ _ hv
      case scalar => intro v hs; cases v <;> simp [scalar] at hs <;> exact trivial
      case tuple =>
        intro vs ws hvs
        try dsimp only
        rr_step' (match_patterns_rr subs (hsub subs (by simp; omega)) subs2 S tys₁ tys₂ v1 v2
          vs ws hsubs hr hvs) with m m' hm
        exact MR.add _ (ev_tuple hvs) hm
      all_goals (intros; exact trivial)
    | literalPattern_ hlit =>
      rename_i b lit lit2
      unfold match_pattern
      simp only [pbinders]
      simp at hk hS
      rr_step (ih lit (by omega) lit2 S tys₁ tys₂ v1 v2 hlit hr) with l' hl
      rw [value_eq_eq hR hv hl]
      split
      · split
        · exact MR.single _ hv
        · exact trivial
      · exact trivial
      · exact trivial
    | alternativePattern_ hsubs =>
      rename_i b subs subs2
      unfold match_pattern
      simp only [pbinders]
      rr_step (match_any_rr subs (hsub subs (by simp; omega)) subs2 S tys₁ tys₂ v1 v2 v w
        hsubs hr hv) with a' ha
      subst ha
      split
      · exact MR.single _ hv
      · exact trivial
    | refinementPattern_ hu hp =>
      rename_i under under2 x pred pred2
      unfold match_pattern
      simp only [pbinders]
      simp at hk hS
      rr_step' (match_all k under (by omega) (by omega) under2 S tys₁ tys₂ v1 v2 v w hu hr hv)
        with m m' hm
      cases m <;> cases m' <;> simp only [MR] at hm
      · exact trivial
      · try dsimp only
        simp only [env_bind]
        rr_step (eqv_bool (ih pred (by omega) pred2 _ _ _ _ _ hp (hr.bind x (ev_iff.1 hv))))
          with b' hb'
        subst hb'
        split
        · exact hm
        · exact trivial
    | unapplyPattern_ hrecs htps hiet hgett hsubs =>
      rename_i b recs recs2 f tps tps2 ie iet iet2 get gett gett2 subs subs2
      unfold match_pattern
      simp only [pbinders]
      simp at hk hS
      simp only [env_types]
      rr_step (eqv_list recs recs2 (fun a ha f hG =>
        ih a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG hr) hrecs) with rs hrs
      rr_step' (call_rr hpred f htps (append_values_ev hrs (show EVs [v] [w] by
        simp [EVs, show evt v w = true from hv]))) with u0 u hu
      rr_step' (call_rr hpred ie hiet (show EVs [u0] [u] by
        simp [EVs, show evt u0 u = true from hu])) with e0 e' he
      rcases eqv_scalar_or he with rfl | ⟨h1, h2⟩
      · split
        · exact trivial
        · rr_step' (call_rr hpred get hgett (show EVs [u0] [u] by
            simp [EVs, show evt u0 u = true from hu])) with g0 g' hg
          rw [patterns_length_eq hsubs]
          rr_step' (match_patterns_rr subs (hsub subs (by simp; omega)) subs2 S tys₁ tys₂ v1 v2
            _ _ hsubs hr (unapplied_ev hg _)) with m m' hm
          exact MR.add _ hv hm
        · exact trivial
      · cases e0 <;> simp [scalar] at h1 <;> cases e' <;> simp [scalar] at h2 <;> exact trivial

end

/-! ### The cases of evaluation -/

theorem vl_rr {r s : Result Value} (h : VL r s) : RR EV r s := by
  cases h with
  | ok h => exact ev_iff.2 h
  | stuck => exact trivial

theorem rr_evt {r s : Result Value} : RR EV r s ↔ RR EVT r s := by
  cases r <;> cases s <;> simp [RR, EV, evt]

theorem rr_evts {r s : Result (List Value)} : RR EVs r s ↔ RR EVTs r s := by
  cases r <;> cases s <;> simp [RR, EVs, evts]

section
variable {O : Oracle} {P : Program} {n : Int} (hO : O.Sound) (hR : RespectsInstances O)
  (hP : NoModel P)
  (hpred : 0 < n → ∀ (e f : Expr) (S : Scope) (tys₁ tys₂ : List TypeBinding)
    (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P (n - 1) (.Env tys₁ v1) e) (eval O P (n - 1) (.Env tys₂ v2) f))
include hO hR hP hpred

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for a subexpression, whose relation is an
assumption. -/
macro "ih_sub" : term => `(ih _ (by omega) _ _ _ _ _ _ (by assumption) (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for the expressions of a list. -/
macro "ih_list" : term => `(fun a ha f hG =>
  ih a (by have := List.sizeOf_lt_of_mem ha; omega) f _ _ _ _ _ hG (by assumption))

set_option hygiene false in
/-- The induction hypothesis of `eval_step` for the expressions of a list of pairs. -/
macro "ih_pairs" : term => `(fun a b hm =>
  And.intro (fun f hG => ih a (by have := pair_size hm; omega) f _ _ _ _ _ hG (by assumption))
    (fun f hG => ih b (by have := pair_size hm; omega) f _ _ _ _ _ hG (by assumption)))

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

/-- A scalar on which both sides are stuck. -/
macro "scalar_stuck" : tactic =>
  `(tactic| (intro v hs; cases v <;> simp [scalar] at hs <;> exact trivial))

omit hO hP in
/-- Evaluating cases that are the same up to type instantiation on values that are, with related
results when no case applies, gives related results. -/
theorem eval_cases_rr (Sz : Nat) (ih : ∀ e : Expr, sizeOf e < Sz → ∀ (f : Expr) (S : Scope)
    (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)) :
    ∀ (cs ds : List MatchCase) (S : Scope) (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding)
      (v w : Value) (r r' : Result Value), sizeOf cs < Sz → MCs S tys₁ cs tys₂ ds →
      VRT S v1 v2 → EV v w → RR EV r r' →
      RR EV (eval_cases O P n (.Env tys₁ v1) v cs r) (eval_cases O P n (.Env tys₂ v2) w ds r')
  | _, _, _, _, _, _, _, _, _, _, _, _, .nil, _, _, hr => by rw [eval_cases, eval_cases]; exact hr
  | .MatchCase p g r0 :: cs, .MatchCase q g2 s0 :: ds, S, tys₁, tys₂, v1, v2, v, w, r, r', hS,
      .cons hp hg hrhs hcs, hvr, hv, hr => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hS
    rw [eval_cases, eval_cases]
    rr_step' (match_all hR hpred Sz ih (sizeOf p + 1) p (by omega) (by omega) q S tys₁ tys₂ v1 v2
      v w hp hvr hv) with m m' hm
    rcases m with _ | bs <;> rcases m' with _ | bs' <;> simp only [MR] at hm
    · exact eval_cases_rr Sz ih cs ds S tys₁ tys₂ v1 v2 v w r r' (by omega) hcs hvr hv hr
    · dsimp only
      have hin := hm S v1 v2 hvr
      cases hg with
      | none => exact ih r0 (by omega) s0 _ _ _ _ _ hrhs hin
      | some hg =>
        rename_i e1 e2
        simp only [Option.some.sizeOf_spec] at hS
        dsimp only
        rr_step (eqv_bool (ih e1 (by omega) e2 _ _ _ _ _ hg hin)) with b hb
        subst hb
        split
        · exact ih r0 (by omega) s0 _ _ _ _ _ hrhs hin
        · exact eval_cases_rr Sz ih cs ds S tys₁ tys₂ v1 v2 v w r r' (by omega) hcs hvr hv hr

set_option maxHeartbeats 8000000 in
/-- Evaluation with the fuel `n` gives related results to expressions that are the same up to
type instantiation, given that it does with the fuel `n - 1`. -/
theorem eval_step : ∀ (e f : Expr) (S : Scope) (tys₁ tys₂ : List TypeBinding)
    (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
    RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f) := by
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ (f : Expr) (S : Scope)
      (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs f S tys₁ tys₂ v1 v2 h hr
    have h0 := h
    cases h <;> (try simp at hs) <;> rw [eval, eval] <;>
      (try simp only [env_bind, env_vars, env_types])
    case variable_ hx => exact vl_rr (hr _ hx)
    case let_ hv hb =>
      rr_step ih_sub with w hw
      exact ih _ (by omega) _ _ _ _ _ _ hb (hr.bind _ (ev_iff.1 hw))
    case application_ =>
      rr_step ih_sub with g hg
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact apply_rr hpred hg hws
    case lambda_ hps hb => exact ev_closure hps hb (hr.capture _ _ [] [])
    case forall_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propAnd_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propOr_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propImplies_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propNot_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propEquals_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case propIf_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case extEquals_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case extElementOfSet_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case extSubsetOf_ => exact ev_prop h0 (hr.capture _ _ [] [])
    case uninterpretedCall_ =>
      rr_step' (eqv_list _ _ ih_list (by assumption)) with vs ws hws
      split
      · exact trivial
      · cases P with
        | Program fs cs ss is eq _ =>
          simp only [NoModel] at hP
          subst hP
          simp only [lookup_interpretation]
          exact trivial
    case functionInvocation_ ht ha =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact call_rr hpred _ ht hws
    case aDT_ ht ha =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact construct_rr hO hpred _ ht _ _ hws
    case isConstructor_ =>
      rr_step ih_sub with w hw
      apply eqv_elim _ _ hw <;> intros <;> exact RR.refl_ev _
    case aDTSelector_ =>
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
    case equals_ =>
      rr_step ih_sub with a' ha
      rr_step ih_sub with b' hb
      rw [value_eq_eq hR ha hb]
      exact RR.refl_ev _
    case tuple_ =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact ev_tuple hws
    case tupleSelect_ =>
      rr_step ih_sub with w hw
      apply eqv_elim _ _ hw
      case tuple => intro vs ws hvs; exact nth_rr _ _ _ hvs
      all_goals (intros; exact RR.refl_ev _)
    case finiteSet_ =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      rr_step (set_insert_all_rr hR _ _ _ _ (show EVs [] [] from values_nil) hws) with zs hz
      exact ev_set hz (tr_resolve hO ‹_›)
    case setAdd_ =>
      rr_step (eqv_set ih_sub) with s' hs'
      rr_step ih_sub with w hw
      rr_step (set_insert_rr hR (set_elems_ev hs') hw) with zs hz
      exact set_with_ev hs' hz
    case elementOfSet_ =>
      rr_step ih_sub with w hw
      rr_step (eqv_set ih_sub) with s' hs'
      rw [set_contains_eq hR (set_elems_ev hs') hw]
      exact RR.refl_ev _
    case subsetOf_ =>
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rw [subset_eq hR (set_elems_ev h1) (set_elems_ev h2)]
      exact RR.refl_ev _
    case setIntersection_ =>
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1)) with zs hz
      exact set_with_ev h1 hz
    case setDifference_ =>
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_filter_rr hR _ (set_elems_ev h2) _ _ (set_elems_ev h1)) with zs hz
      exact set_with_ev h1 hz
    case setUnion_ =>
      rr_step (eqv_set ih_sub) with s1 h1
      rr_step (eqv_set ih_sub) with s2 h2
      rr_step (set_insert_all_rr hR _ _ _ _ (set_elems_ev h1) (set_elems_ev h2)) with zs hz
      exact set_with_ev h1 hz
    case finiteBag_ =>
      rr_step (eqv_bag_entries hR _ _ _ _ ih_pairs (by assumption)
        (show EB [] [] from bag_nil)) with zs hz
      exact ev_bag hz (tr_resolve hO ‹_›)
    case bagAdd_ =>
      rr_step (eqv_bag ih_sub) with s' hs'
      rr_step ih_sub with w hw
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      split
      rotate_left
      · exact trivial
      · exact trivial
      rr_step (bag_set_rr hR _ (bag_entries_eb hs') hw) with zs hz
      exact bag_with_ev hs' hz
    case multiplicityInBag_ =>
      rr_step ih_sub with w hw
      rr_step (eqv_bag ih_sub) with s' hs'
      rw [bag_get_eq hR (bag_entries_eb hs') hw]
      exact RR.refl_ev _
    case bagIntersection_ =>
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _ (show EB [] [] from bag_nil)
        (bag_entries_eb h1)) with zs hz
      exact bag_with_ev h1 hz
    case bagDifference_ =>
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_merge_rr hR _ (bag_entries_eb h2) _ _ _ _ (show EB [] [] from bag_nil)
        (bag_entries_eb h1)) with zs hz
      exact bag_with_ev h1 hz
    case bagUnion_ =>
      rr_step (eqv_bag ih_sub) with s1 h1
      rr_step (eqv_bag ih_sub) with s2 h2
      rr_step (bag_add_all_rr hR _ _ _ _ (bag_entries_eb h1) (bag_entries_eb h2)) with zs hz
      exact bag_with_ev h1 hz
    case finiteMap_ _ _ hkT hvT =>
      rr_step (eqv_map_entries hR _ _ _ _ ih_pairs (by assumption)
        (show EM [] [] from map_nil)) with zs hz
      rr_step ih_sub with d' hd
      exact ev_map hz hd (tr_resolve hO hkT) (tr_resolve hO hvT)
    case mapApply_ =>
      rr_step ih_sub with m' hm
      rr_step ih_sub with k' hk
      apply eqv_elim _ _ hm
      case scalar => scalar_stuck
      case map => intro kt lt vt ut xs ys d e hxs hde _ _; exact map_get_rr hR hxs hk hde
      all_goals (intros; exact trivial)
    case mapUpdated_ =>
      rr_step ih_sub with m' hm
      rr_step ih_sub with k' hk
      rr_step ih_sub with v' hv
      apply eqv_elim _ _ hm
      case scalar => scalar_stuck
      case map =>
        intro kt lt vt ut xs ys d e hxs hde hkt hvt
        dsimp only
        rr_step (map_put_rr hR hxs hk hv) with zs hz
        exact ev_map hz hde hkt hvt
      all_goals (intros; exact trivial)
    case mapMerge_ =>
      rr_step (eqv_set ih_sub) with ks' hks
      rr_step ih_sub with m1' hm1
      rr_step ih_sub with m2' hm2
      apply eqv_elim _ _ hm1
      case scalar => scalar_stuck
      case map =>
        intro kt lt vt ut xs ys d e hxs hde hkt hvt
        apply eqv_elim _ _ hm2
        case scalar => scalar_stuck
        case map =>
          intro kt2 lt2 vt2 ut2 xs2 ys2 d2 e2 hxs2 hde2 hkt2 hvt2
          dsimp only
          rr_step (map_without_rr hR (set_elems_ev hks) _ _ hxs2) with rest hrest
          rr_step (map_take_rr hR hxs hde _ _ _ _ hrest (set_elems_ev hks)) with zs hz
          exact ev_map hz hde2 hkt2 hvt2
        all_goals (intros; exact trivial)
      all_goals (intros; exact trivial)
    case fPFMA_ =>
      rr_step (eqv_rm ih_sub) with m' hm
      subst hm
      rr_step' ih_sub with a a' ha
      rr_step' ih_sub with b b' hb
      rr_step' ih_sub with c c' hc
      by_scalar ha a a'
      by_scalar hb b b'
      by_scalar hc c c'
      exact RR.refl_ev _
    case choose_ ht ha htp hpr =>
      rr_step' (eqv_list _ _ ih_list ha) with vs ws hws
      split
      · exact trivial
      · cases P with
        | Program fs cs ss is eq _ =>
          simp only [NoModel] at hP
          subst hP
          simp only [lookup_interpretation]
          exact trivial
    case ensuring_ hb1 hp1 =>
      rr_step (ih _ (by omega) _ _ _ _ _ _ hb1 hr) with w hw
      rr_step (eqv_bool (ih _ (by omega) _ _ _ _ _ _ hp1 (hr.bind _ (ev_iff.1 hw)))) with b hb
      subst hb
      split
      · exact hw
      · exact trivial
    case matchExpr_ hs1 hc =>
      rr_step (ih _ (by omega) _ _ _ _ _ _ hs1 hr) with w hw
      exact eval_cases_rr hR hpred s ih _ _ _ _ _ _ _ _ _ _ _ (by omega) hc hr hw trivial
    case passes_ hi ho hc =>
      rr_step (ih _ (by omega) _ _ _ _ _ _ ho hr) with o' ho'
      rr_step (ih _ (by omega) _ _ _ _ _ _ hi hr) with w hw
      rr_step (eval_cases_rr hR hpred s ih _ _ _ _ _ _ _ _ _ (.Ok _) (.Ok o') (by omega) hc hr hw
        ho') with r' hr2
      rw [value_eq_eq hR ho' hr2]
      exact RR.refl_ev _
    case jVMDivision_ =>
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
    case jVMRemainder_ =>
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
    case jVMShiftLeft_ =>
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case jVMAShiftRight_ =>
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case jVMLShiftRight_ =>
      rr_step' ih_sub with x x' hx
      rr_step' ih_sub with y y' hy
      exact jvm_shift_rr _ hx hy
    case finiteArray_ =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact ev_array hws
    case largeArray_ hes hd hsz =>
      rr_step (eqv_entries _ _ (fun i a hm f hG => ih a (by
        have := List.sizeOf_lt_of_mem hm
        simp only [ArrayEntry.ArrayEntry.sizeOf_spec] at this
        omega) f _ _ _ _ _ hG hr) hes) with fs hfs
      rr_step (ih _ (by omega) _ _ _ _ _ _ hd hr) with d' hd'
      rr_step (eqv_index (ih _ (by omega) _ _ _ _ _ _ hsz hr)) with k hk
      subst hk
      split
      · exact trivial
      · exact ev_array (array_fill_ev hd' hfs _ _ _ (Nat.le_refl _))
    case arraySelect_ =>
      rr_step (eqv_array ih_sub) with ws hws
      rr_step (eqv_index ih_sub) with k hk
      subst hk
      exact array_get_rr _ _ _ hws
    case arrayUpdated_ =>
      rr_step (eqv_array ih_sub) with ws hws
      rr_step (eqv_index ih_sub) with k hk
      subst hk
      rr_step ih_sub with v' hv
      rr_step (array_set_rr hv _ _ _ hws) with zs hz
      exact ev_array hz
    case arrayLength_ =>
      rr_step (eqv_array ih_sub) with ws hws
      rw [values_length_eq hws]
      exact RR.refl_ev _
    case max_ =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      exact int_max_rr _ _ hws
    case sizedADT_ ht ha hsz =>
      rr_step (eqv_list _ _ ih_list (by assumption)) with ws hws
      rr_step ih_sub with m hm
      exact construct_rr hO hpred _ ht _ _ hws
    all_goals eqv_auto

end

theorem eval_instance_k {O : Oracle} {P : Program} (hO : O.Sound) (hR : RespectsInstances O)
    (hP : NoModel P) : ∀ (k : Nat) (n : Int), n.toNat ≤ k → ∀ (e f : Expr) (S : Scope)
      (tys₁ tys₂ : List TypeBinding) (v1 v2 : List Binding), ER S tys₁ e tys₂ f → VRT S v1 v2 →
      RR EV (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f)
  | 0, _, _ => eval_step hO hR hP fun h => absurd h (by omega)
  | k + 1, n, _ => eval_step hO hR hP fun _ => eval_instance_k hO hR hP k (n - 1) (by omega)

/-- Evaluation gives results that are the same up to type instantiation to two expressions that
are, in environments that give such values to the variables in scope. -/
theorem eval_instance {O : Oracle} {P : Program} (hO : O.Sound) (hR : RespectsInstances O)
    (hP : NoModel P) (n : Int) {e f : Expr} {S : Scope} {tys₁ tys₂ : List TypeBinding}
    {v1 v2 : List Binding} (h : ER S tys₁ e tys₂ f) (hr : VRT S v1 v2) :
    RR EVT (eval O P n (.Env tys₁ v1) e) (eval O P n (.Env tys₂ v2) f) :=
  rr_evt.1 (eval_instance_k hO hR hP _ n (Nat.le_refl _) e f S tys₁ tys₂ v1 v2 h hr)

/-- Closures that are the same up to type instantiation have such results on such arguments. -/
theorem apply_instance {O : Oracle} {P : Program} (hO : O.Sound) (hR : RespectsInstances O)
    (hP : NoModel P) (n : Int) {f g : Value} {vs ws : List Value} (hf : EVT f g)
    (hv : EVTs vs ws) : RR EVT (apply O P n f vs) (apply O P n g ws) :=
  rr_evt.1 (apply_rr (fun _ => eval_instance_k hO hR hP _ (n - 1) (Nat.le_refl _))
    (ev_iff.2 hf) (evs_iff.2 hv))

/-- A function has results that are the same up to type instantiation at type arguments and on
arguments that are. -/
theorem call_instance {O : Oracle} {P : Program} (hO : O.Sound) (hR : RespectsInstances O)
    (hP : NoModel P) (n : Int) (f : Id) {tps₁ tps₂ : List Ty} {tenv₁ tenv₂ : List TypeBinding}
    (ht : TRs Scope.all tenv₁ tps₁ tenv₂ tps₂) {vs ws : List Value} (hv : EVTs vs ws) :
    RR EVT (call O P n f tps₁ tenv₁ vs) (call O P n f tps₂ tenv₂ ws) :=
  rr_evt.1 (call_rr (fun _ => eval_instance_k hO hR hP _ (n - 1) (Nat.le_refl _)) f ht
    (evs_iff.2 hv))

end Stainless.Instance
