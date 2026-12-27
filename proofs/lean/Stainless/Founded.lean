/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Guarded

/-!
# Well-founded questions

`Oracle.Sound` states the equation of a question of types or truth only where the question is
well-founded (`Oracle.WF`): where its definition determines its answer (`Oracle.Det`), from the
answers of the questions it consults as far as its answer depends on them (`Oracle.detStep`), and
so on in finitely many steps. `Oracle.Det` is the least relation closed under these steps
(`Oracle.Det.closed`), and a fixed point of them (`Oracle.Det.unfold`), with its induction
principle (`Oracle.Det.induct`).

Determination gives each well-founded question one answer (`Oracle.Det.functional`), a sound
oracle gives that answer (`Oracle.Sound.det`), and every oracle that is sound on the functions
that aren't questions has answers that make it sound (`Oracle.exists_sound`).
-/

namespace Stainless.Semantics

variable {O : Oracle}

attribute [simp] prim_has_type

/-- A relation that gives each question at most one answer. -/
def Functional (D : Question → Bool → Prop) : Prop := ∀ q β β', D q β → D q β' → β = β'

/-- A step of the determination of answers, from a relation below `D`. -/
def Oracle.step (O : Oracle) (D : Question → Bool → Prop) (q : Question) (β : Bool) : Prop :=
  ∃ E : Question → Bool → Prop, (∀ q β, E q β → D q β) ∧ Functional E ∧ O.detStep E q β

theorem Oracle.step_mono {D D' : Question → Bool → Prop} (h : ∀ q β, D q β → D' q β)
    {q : Question} {β : Bool} : O.step D q β → O.step D' q β
  | ⟨E, hE, hf, hs⟩ => ⟨E, fun q β e => h q β (hE q β e), hf, hs⟩

theorem Oracle.Det.induct (M : Question → Bool → Prop) (hM : ∀ q β, O.step M q β → M q β)
    {q : Question} {β : Bool} (h : O.Det q β) : M q β :=
  h M fun q β ⟨E, hE, hf, hs⟩ => hM q β ⟨E, hE, hf, hs⟩

theorem Oracle.Det.closed {q : Question} {β : Bool} (h : O.step O.Det q β) : O.Det q β :=
  fun D hD => hD q β (by
    obtain ⟨E, hE, hf, hs⟩ := h
    exact ⟨E, fun r γ e => hE r γ e D hD, hf, hs⟩)

theorem Oracle.Det.unfold {q : Question} {β : Bool} (h : O.Det q β) : O.step O.Det q β :=
  Oracle.Det.induct (O.step O.Det)
    (fun _ _ hs => Oracle.step_mono (fun _ _ => Oracle.Det.closed) hs) h

theorem Oracle.Det.wf {q : Question} {β : Bool} (h : O.Det q β) : O.WF q := ⟨β, h⟩

/-- Answers that agree with every answer of `E` and `E'`, where these agree. -/
noncomputable def combine (E E' : Question → Bool → Prop) (r : Question) : Bool :=
  open Classical in
  if h : ∃ γ, E r γ then h.choose else if h' : ∃ γ, E' r γ then h'.choose else false

theorem combine_left {E E' : Question → Bool → Prop} (hf : Functional E) {r γ} (h : E r γ) :
    combine E E' r = γ := by
  have he : ∃ γ, E r γ := ⟨γ, h⟩
  unfold combine; rw [dite_eq_left_of_eq_true (eq_true he)]
  exact hf _ _ _ he.choose_spec h

theorem combine_right {E E' : Question → Bool → Prop} (hf' : Functional E')
    (hagree : ∀ r γ γ', E r γ → E' r γ' → γ = γ') {r γ} (h : E' r γ) :
    combine E E' r = γ := by
  unfold combine
  split
  · next he => exact hagree _ _ _ he.choose_spec h
  · next he =>
    have he' : ∃ γ, E' r γ := ⟨γ, h⟩
    rw [dite_eq_left_of_eq_true (eq_true he')]
    exact hf' _ _ _ he'.choose_spec h

/-- Determination gives a question at most one answer. -/
theorem Oracle.Det.functional : Functional O.Det := by
  intro q β β' h
  revert β'
  refine Oracle.Det.induct (fun q β => ∀ β', O.Det q β' → β = β') ?_ h
  rintro q β ⟨E, hE, hf, hs⟩ β' h'
  obtain ⟨E', hE', hf', hs'⟩ := h'.unfold
  have hagree : ∀ r γ γ', E r γ → E' r γ' → γ = γ' := fun r γ γ' e e' => hE r γ e γ' (hE' r γ' e')
  have h1 := hs (combine E E') fun r γ e => combine_left hf e
  have h2 := hs' (combine E E') fun r γ e => combine_right hf' hagree e
  exact h1.symm.trans h2

/-- A question whose answers the questions it consults determine. -/
theorem Oracle.Det.step {q : Question} {β : Bool} (h : O.detStep O.Det q β) : O.Det q β :=
  Oracle.Det.closed ⟨O.Det, fun _ _ e => e, Oracle.Det.functional, h⟩

/-- Questions of the same definition have the same determined answers. -/
theorem Oracle.Det.of_rhs {q q' : Question} {β : Bool} (h : O.Det q β)
    (e : ∀ qa, O.rhsWith qa q' = O.rhsWith qa q) : O.Det q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.Det.closed ⟨E, hE, hf, fun qa hqa => (e qa).trans (hs qa hqa)⟩

/-- A question whose definition gives its answer without consulting any. -/
theorem Oracle.Det.leaf {q : Question} {β : Bool} (h : O.detStep (fun _ _ => False) q β) :
    O.Det q β :=
  Oracle.Det.closed ⟨_, fun _ _ e => e.elim, fun _ _ _ e => e.elim, h⟩

/-! ## The definitions of the questions, with the oracle's answers -/

@[simp] theorem value_holds_with_answer (P : Program) (v : Value) :
    value_holds_with O O.answer P v = value_holds O P v := by
  cases v <;> rfl

@[simp] theorem all_hold_with_answer (P : Program) (env : Env) (es : List Expr) :
    all_hold_with O O.answer P env es = all_hold O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [all_hold_with, all_hold, ih]; rfl

@[simp] theorem some_holds_with_answer (P : Program) (env : Env) (es : List Expr) :
    some_holds_with O O.answer P env es = some_holds O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [some_holds_with, some_holds, ih]; rfl

@[simp] theorem value_fails_with_answer (P : Program) (v : Value) :
    value_fails_with O O.answer P v = value_fails O P v := by
  cases v <;> rfl

@[simp] theorem some_fails_with_answer (P : Program) (env : Env) (es : List Expr) :
    some_fails_with O O.answer P env es = some_fails O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [some_fails_with, some_fails, ih]; rfl

@[simp] theorem all_fail_with_answer (P : Program) (env : Env) (es : List Expr) :
    all_fail_with O O.answer P env es = all_fail O P env es := by
  induction es with
  | nil => rfl
  | cons e rest ih => simp only [all_fail_with, all_fail, ih]; rfl

@[simp] theorem all_ext_equal_with_answer (P : Program) (xs ys : List Value) :
    all_ext_equal_with O O.answer P xs ys = all_ext_equal O P xs ys := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x rest ih => cases ys <;> simp only [all_ext_equal_with, all_ext_equal, ih] <;> rfl

@[simp] theorem ext_member_with_answer (P : Program) (xs : List Value) (v : Value) :
    ext_member_with O O.answer P xs v = ext_member O P xs v := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [ext_member_with, ext_member, ih]; rfl

theorem ext_member_with_answer_eq : ext_member_with O O.answer = ext_member O := by
  funext; simp

@[simp] theorem ext_subset_with_answer (P : Program) (xs ys : List Value) :
    ext_subset_with O O.answer P xs ys = ext_subset O P xs ys := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [ext_subset_with, ext_subset, ih, ext_member_with_answer]

theorem ext_subset_with_answer_eq : ext_subset_with O O.answer = ext_subset O := by
  funext; simp

section
open Classical

mutual
@[simp] theorem same_upto_with_answer (P : Program) (n : Int) (a b : Value) :
    same_upto_with O O.answer P n a b = same_upto O P n a b := by
  rw [same_upto_with.eq_def, same_upto.eq_def]
  by_cases h : n ≤ 0
  · simp only [h, dite_true]
  · simp only [h, dite_false]
    cases a <;> cases b <;> (try rfl)
    case neg.ClosureV.ClosureV ps bd cenv _ _ _ =>
      have ih : ∀ x y, same_upto_with O O.answer P (n - 1) x y = same_upto O P (n - 1) x y :=
        fun x y => same_upto_with_answer P (n - 1) x y
      simp only [apply_with_answer_eq, ih]; rfl
    case neg.TupleV.TupleV xs ys => simp only [all_same_upto_with_answer P n xs ys]
    case neg.SetV.SetV xs _ ys =>
      simp only [same_subset_with_answer P n xs ys, same_subset_with_answer P n ys xs]
    case neg.BagV.BagV xs _ ys =>
      simp only [same_counts_with_answer P n [] xs ys, same_counts_with_answer P n [] ys xs]
    case neg.MapV.MapV xs d _ _ ys e =>
      simp only [same_upto_with_answer P n d e, same_entries_of_with_answer P n [] xs ys e,
        same_entries_of_with_answer P n [] ys xs d]
    case neg.ADTV.ADTV c _ xs _ _ ys =>
      simp only [all_same_upto_with_answer P n xs ys]
termination_by (n.toNat, sizeOf a + sizeOf b, 0)

@[simp] theorem all_same_upto_with_answer (P : Program) (n : Int) (xs ys : List Value) :
    all_same_upto_with O O.answer P n xs ys = all_same_upto O P n xs ys := by
  match xs, ys with
  | [], ys => cases ys <;> simp only [all_same_upto_with, all_same_upto]
  | _ :: _, [] => simp only [all_same_upto_with, all_same_upto]
  | x :: rest, y :: more =>
    simp only [all_same_upto_with, all_same_upto, same_upto_with_answer P n x y,
      all_same_upto_with_answer P n rest more]
termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)

@[simp] theorem same_member_with_answer (P : Program) (n : Int) (xs : List Value) (v : Value) :
    same_member_with O O.answer P n xs v = same_member O P n xs v := by
  match xs with
  | [] => simp only [same_member_with, same_member]
  | x :: rest =>
    simp only [same_member_with, same_member, same_upto_with_answer P n v x,
      same_member_with_answer P n rest v]
termination_by (n.toNat, sizeOf xs + sizeOf v, 0)

@[simp] theorem same_subset_with_answer (P : Program) (n : Int) (xs ys : List Value) :
    same_subset_with O O.answer P n xs ys = same_subset O P n xs ys := by
  match xs with
  | [] => simp only [same_subset_with, same_subset]
  | x :: rest =>
    simp only [same_subset_with, same_subset, same_member_with_answer P n ys x,
      same_subset_with_answer P n rest ys]
termination_by (n.toNat, sizeOf xs + sizeOf ys, 0)

@[simp] theorem same_count_with_answer (P : Program) (n : Int) (ys : List BagEntry) (v : Value) :
    same_count_with O O.answer P n ys v = same_count O P n ys v := by
  match ys with
  | [] => simp only [same_count_with, same_count]
  | .BagEntry y k :: rest =>
    simp only [same_count_with, same_count, same_upto_with_answer P n v y,
      same_count_with_answer P n rest v]
termination_by (n.toNat, sizeOf ys + sizeOf v, 0)

@[simp] theorem same_element_with_answer (P : Program) (n : Int) (seen : List BagEntry) (x : Value) :
    same_element_with O O.answer P n seen x = same_element O P n seen x := by
  match seen with
  | [] => simp only [same_element_with, same_element]
  | .BagEntry y k :: rest =>
    simp only [same_element_with, same_element, same_upto_with_answer P n x y,
      same_element_with_answer P n rest x]
termination_by (n.toNat, sizeOf seen + sizeOf x, 0)

@[simp] theorem same_counts_with_answer (P : Program) (n : Int) (seen xs ys : List BagEntry) :
    same_counts_with O O.answer P n seen xs ys = same_counts O P n seen xs ys := by
  match xs with
  | [] => simp only [same_counts_with, same_counts]
  | .BagEntry x k :: rest =>
    simp only [same_counts_with, same_counts, same_element_with_answer P n seen x,
      same_count_with_answer P n rest x, same_count_with_answer P n ys x,
      same_counts_with_answer P n (.BagEntry x k :: seen) rest ys]
termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys, sizeOf xs)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)

@[simp] theorem same_entry_with_answer (P : Program) (n : Int) (ys : List MapEntry) (e k v : Value) :
    same_entry_with O O.answer P n ys e k v = same_entry O P n ys e k v := by
  match ys with
  | [] => simp only [same_entry_with, same_entry, same_upto_with_answer P n v e]
  | .MapEntry k2 v2 :: rest =>
    simp only [same_entry_with, same_entry, same_upto_with_answer P n k k2,
      same_upto_with_answer P n v v2, same_entry_with_answer P n rest e k v]
termination_by (n.toNat, sizeOf ys + sizeOf e + sizeOf k + sizeOf v, 0)

@[simp] theorem same_key_with_answer (P : Program) (n : Int) (seen : List MapEntry) (k : Value) :
    same_key_with O O.answer P n seen k = same_key O P n seen k := by
  match seen with
  | [] => simp only [same_key_with, same_key]
  | .MapEntry k2 v2 :: rest =>
    simp only [same_key_with, same_key, same_upto_with_answer P n k k2,
      same_key_with_answer P n rest k]
termination_by (n.toNat, sizeOf seen + sizeOf k, 0)

@[simp] theorem same_entries_of_with_answer (P : Program) (n : Int) (seen xs ys : List MapEntry)
    (e : Value) :
    same_entries_of_with O O.answer P n seen xs ys e = same_entries_of O P n seen xs ys e := by
  match xs with
  | [] => simp only [same_entries_of_with, same_entries_of]
  | .MapEntry k v :: rest =>
    simp only [same_entries_of_with, same_entries_of, same_key_with_answer P n seen k,
      same_entry_with_answer P n ys e k v,
      same_entries_of_with_answer P n (.MapEntry k v :: seen) rest ys e]
termination_by (n.toNat, sizeOf seen + sizeOf xs + sizeOf ys + sizeOf e, sizeOf xs)
decreasing_by all_goals (simp_wf; simp only [Prod.lex_def, true_and, Nat.lt_irrefl, false_or]; omega)
end

end

theorem same_with_answer_eqs :
    same_upto_with O O.answer = same_upto O ∧ all_same_upto_with O O.answer = all_same_upto O :=
  ⟨by funext; simp, by funext; simp⟩

theorem with_answer_eqs :
    value_holds_with O O.answer = value_holds O ∧ all_hold_with O O.answer = all_hold O ∧
      some_holds_with O O.answer = some_holds O ∧ all_ext_equal_with O O.answer = all_ext_equal O :=
  ⟨by funext; simp, by funext; simp, by funext; simp, by funext; simp⟩

theorem with_answer_eqs' :
    value_fails_with O O.answer = value_fails O ∧ some_fails_with O O.answer = some_fails O ∧
      all_fail_with O O.answer = all_fail O :=
  ⟨by funext; simp, by funext; simp, by funext; simp⟩

/-- The definition of a question with the oracle's answers, as `Oracle.Sound` states it. -/
macro "answer_rhs" h:ident : tactic => `(tactic| (
  simp only [Oracle.rhsWith] at $h:ident
  try rw [with_answer_eqs.1] at $h:ident
  try rw [with_answer_eqs.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.1] at $h:ident
  try rw [with_answer_eqs.2.2.2] at $h:ident
  try rw [with_answer_eqs'.1] at $h:ident
  try rw [with_answer_eqs'.2.1] at $h:ident
  try rw [with_answer_eqs'.2.2] at $h:ident
  try rw [same_with_answer_eqs.1] at $h:ident
  try rw [same_with_answer_eqs.2] at $h:ident
  try rw [ext_member_with_answer_eq] at $h:ident
  try rw [ext_subset_with_answer_eq] at $h:ident
  try rw [eval_with_answer_eq] at $h:ident
  try rw [call_with_answer_eq] at $h:ident
  try rw [apply_with_answer_eq] at $h:ident))

/-- The rewrites from the definitions with the oracle's answers to those with the oracle. -/
macro "answer_eqs" : tactic => `(tactic| (
  (try rw [with_answer_eqs.1]); (try rw [with_answer_eqs.2.1])
  (try rw [with_answer_eqs.2.2.1]); (try rw [with_answer_eqs.2.2.2])
  (try rw [with_answer_eqs'.1]); (try rw [with_answer_eqs'.2.1])
  (try rw [with_answer_eqs'.2.2]); (try rw [same_with_answer_eqs.1])
  (try rw [same_with_answer_eqs.2]); (try rw [ext_member_with_answer_eq])
  (try rw [ext_subset_with_answer_eq]); (try rw [eval_with_answer_eq])
  (try rw [call_with_answer_eq]); (try rw [apply_with_answer_eq])))

/-- A bound type parameter has the definition of the type it stands for. -/
theorem Oracle.rhsWith_tparam (qa : Question → Bool) {P : Program} {env : Env} {v : Value}
    {x y : Id} {u : Ty} {uenv : List TypeBinding}
    (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv)) :
    O.rhsWith qa (.has_type P env v (.TypeParameter x)) =
      O.rhsWith qa (.has_type P (.Env uenv []) v u) :=
  calc O.rhsWith qa (.has_type P env v (.TypeParameter x))
      = O.rhs_has_type qa P (.Env uenv []) v u := by
        simp only [Oracle.rhsWith]
        split
        next _ _ _ h => rw [hl] at h; cases h; rfl
        next h => rw [hl] at h; cases h
    _ = _ := Oracle.rhs_has_type_eq ..

/-- An unbound type parameter has the values of its own. -/
theorem Oracle.rhsWith_tparam_none (qa : Question → Bool) {P : Program} {env : Env} {v : Value}
    {x : Id} (hl : lookup_type (env_types env) x = none) :
    O.rhsWith qa (.has_type P env v (.TypeParameter x)) =
      (match v with | .GenericV y _ => decide (x = y) | _ => false) := by
  simp only [Oracle.rhsWith]
  split
  next _ _ _ h => rw [hl] at h; cases h
  next => rfl

theorem Oracle.WF.tparam {P : Program} {env : Env} {v : Value} {x y : Id} {u : Ty}
    {uenv : List TypeBinding} (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv))
    (h : O.WF (.has_type P env v (.TypeParameter x))) : O.WF (.has_type P (.Env uenv []) v u) :=
  let ⟨β, h⟩ := h
  ⟨β, h.of_rhs fun qa => (Oracle.rhsWith_tparam qa hl).symm⟩

/-- The type a bound type parameter stands for, with its environment, is smaller than the
parameter with its own. -/
theorem Oracle.tparam_sizeOf {env : Env} {x y : Id} {u : Ty} {uenv : List TypeBinding}
    (hl : lookup_type (env_types env) x = some (.TypeBinding y u uenv)) :
    sizeOf (Env.Env uenv []) + sizeOf u < sizeOf env + sizeOf (Ty.TypeParameter x) := by
  have h1 := lookup_type_sizeOf hl
  have h2 := env_types_sizeOf env
  simp only [Env.Env.sizeOf_spec, Ty.TypeParameter.sizeOf_spec, List.nil.sizeOf_spec]
  omega

theorem Oracle.Sound.answer_has_type (hO : O.Sound) (n : Nat) :
    ∀ (P : Program) (env : Env) (v : Value) (t : Ty), sizeOf env + sizeOf t < n →
      O.WF (.has_type P env v t) →
      O.answer (.has_type P env v t) = O.rhsWith O.answer (.has_type P env v t) := by
  induction n with
  | zero => intro _ _ _ _ h; omega
  | succ n ih =>
    intro P env v t hn hq
    have e := hO.has_type P env v t hq
    cases t
    case TypeParameter x =>
      cases hl : lookup_type (env_types env) x with
      | none =>
        simp only [hl] at e
        simp only [Oracle.rhsWith]
        split
        next _ _ _ h => rw [hl] at h; cases h
        next => exact e
      | some b =>
        obtain ⟨y, u, uenv⟩ := b
        simp only [hl] at e
        rw [Oracle.rhsWith_tparam _ hl, ← ih _ _ _ _ (by have := Oracle.tparam_sizeOf hl; omega)
          (hq.tparam hl)]
        exact e
    all_goals (simp only [Oracle.rhsWith]; answer_eqs; exact e)

/-- A sound oracle answers each well-founded question as its definition does. -/
theorem Oracle.Sound.answer (hO : O.Sound) {q : Question} (hq : O.WF q) :
    O.answer q = O.rhsWith O.answer q := by
  cases q
  case has_type P env v t => exact hO.answer_has_type _ P env v t (Nat.lt_succ_self _) hq
  all_goals simp only [Oracle.rhsWith]
  all_goals
    (try rw [with_answer_eqs.1]) <;> (try rw [with_answer_eqs.2.1]) <;>
    (try rw [with_answer_eqs.2.2.1]) <;> (try rw [with_answer_eqs.2.2.2]) <;>
    (try rw [with_answer_eqs'.1]) <;> (try rw [with_answer_eqs'.2.1]) <;>
    (try rw [with_answer_eqs'.2.2]) <;> (try rw [ext_member_with_answer_eq]) <;>
    (try rw [ext_member_with_answer_eq]) <;>
    (try rw [ext_subset_with_answer_eq]) <;>
    (try rw [same_with_answer_eqs.1]) <;> (try rw [same_with_answer_eqs.2]) <;>
    (try rw [eval_with_answer_eq]) <;>
    (try rw [call_with_answer_eq]) <;> (try rw [apply_with_answer_eq])
  all_goals first
    | exact hO.holds _ _ _ hq
    | exact hO.assumption_holds _ _ _ hq
    | exact hO.assumption_fails _ _ _ hq
    | exact hO.invariant_holds _ _ _ _ _ hq
    | exact hO.function_has_type _ _ _ _ _ hq
    | exact hO.pi_has_type _ _ _ _ _ hq
    | exact hO.function_terminates _ _ _ _ hq
    | exact hO.pi_terminates _ _ _ _ hq
    | exact hO.congruent _ _ hq
    | exact hO.sigma_has_type _ _ _ _ _ hq
    | exact hO.have_types _ _ _ _ hq
    | exact hO.params_have_types _ _ _ _ hq
    | exact hO.all_have_type _ _ _ _ hq
    | exact hO.bag_has_type _ _ _ _ hq
    | exact hO.map_has_type _ _ _ _ _ hq
    | exact hO.prop_holds _ _ _ hq
    | exact hO.prop_fails _ _ _ hq
    | exact hO.fails _ _ _ hq
    | exact hO.ext_equal _ _ _ hq

/-- An oracle that is sound on the functions that aren't questions, and answers each
well-founded question as its definition does, is sound. -/
theorem Oracle.Sound.of_answer (hO : O.SoundRest)
    (h : ∀ q, O.WF q → O.answer q = O.rhsWith O.answer q) : O.Sound :=
  { hO with
    has_type := fun x0 x1 x2 x3 hq => by
      have e := h _ hq
      cases x3
      case TypeParameter x =>
        cases hl : lookup_type (env_types x1) x with
        | none =>
          simp only [Oracle.rhsWith] at e
          simp only [hl]
          split at e
          next _ _ _ h => rw [hl] at h; cases h
          next => exact e
        | some b =>
          obtain ⟨y, u, uenv⟩ := b
          simp only [hl]
          exact e.trans ((Oracle.rhsWith_tparam _ hl).trans (h _ (hq.tparam hl)).symm)
      all_goals (answer_rhs e; exact e),
    holds := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    invariant_holds := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    function_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    pi_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    function_terminates := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    pi_terminates := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    congruent := fun x0 x1 hq => by have e := h _ hq; answer_rhs e; exact e,
    sigma_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    have_types := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    params_have_types := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    all_have_type := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    bag_has_type := fun x0 x1 x2 x3 hq => by have e := h _ hq; answer_rhs e; exact e,
    map_has_type := fun x0 x1 x2 x3 x4 hq => by have e := h _ hq; answer_rhs e; exact e,
    prop_holds := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    prop_fails := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    fails := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    assumption_holds := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    assumption_fails := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e,
    ext_equal := fun x0 x1 x2 hq => by have e := h _ hq; answer_rhs e; exact e }

/-- A sound oracle gives each well-founded question the answer that determination gives it. -/
theorem Oracle.Sound.det (hO : O.Sound) {q : Question} {β : Bool} (h : O.Det q β) :
    O.answer q = β := by
  have := Oracle.Det.induct (fun q β => O.Det q β ∧ O.answer q = β) ?_ h
  · exact this.2
  rintro q β ⟨E, hE, hf, hs⟩
  have hd : O.Det q β :=
    Oracle.Det.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩
  exact ⟨hd, (hO.answer hd.wf).trans (hs O.answer fun r γ e => (hE r γ e).2)⟩

/-- Two sound oracles that agree on the functions that aren't questions agree on the well-founded
questions. -/
theorem Oracle.Sound.unique {O' : Oracle} (hO : O.Sound) (hO' : O'.Sound)
    (hrest : O'.rhsWith = O.rhsWith) {q : Question} (hq : O.WF q) : O.answer q = O'.answer q := by
  obtain ⟨β, h⟩ := hq
  have h' : O'.Det q β := by
    unfold Oracle.Det Oracle.detStep at *
    rw [hrest]; exact h
  rw [hO.det h, hO'.det h']

/-! ## Existence -/

set_option smartUnfolding false in
/-- The definitions of the questions don't depend on the oracle's answers, since evaluation asks
no question: the kernel sees it by unfolding them. -/
theorem Oracle.rhsWith_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).rhsWith = O.rhsWith := by
  delta Oracle.rhsWith
  with_unfolding_all rfl

@[simp] theorem Oracle.answer_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).answer = qa := by
  funext q
  cases q <;> rfl

theorem Oracle.det_withAnswers (qa : Question → Bool) :
    (O.withAnswers qa).Det = O.Det := by
  unfold Oracle.Det Oracle.detStep
  rw [Oracle.rhsWith_withAnswers]

set_option smartUnfolding false in
theorem Oracle.soundRest_withAnswers (hO : O.SoundRest) (qa : Question → Bool) :
    (O.withAnswers qa).SoundRest := by
  cases hO
  constructor <;> with_unfolding_all assumption

/-- The answers that determination gives, and `false` to the questions that aren't well-founded. -/
noncomputable def Oracle.detAnswer (O : Oracle) (q : Question) : Bool :=
  open Classical in
  if h : ∃ β, O.Det q β then h.choose else false

theorem Oracle.detAnswer_eq {q : Question} {β : Bool} (h : O.Det q β) : O.detAnswer q = β := by
  have he : ∃ β, O.Det q β := ⟨β, h⟩
  unfold Oracle.detAnswer; rw [dite_eq_left_of_eq_true (eq_true he)]
  exact Oracle.Det.functional _ _ _ he.choose_spec h

/-- Every oracle that is sound on the functions that aren't questions, with the answers that
determination gives, is sound. -/
theorem Oracle.sound_detAnswer (hO : O.SoundRest) : (O.withAnswers O.detAnswer).Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.det_withAnswers] at h
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  rw [Oracle.detAnswer_eq h]
  exact (hs _ fun r γ e => Oracle.detAnswer_eq (hE r γ e)).symm

/-- An oracle that is sound on the functions that aren't questions has answers to the questions
that make it sound. -/
theorem Oracle.exists_sound (hO : O.SoundRest) :
    ∃ qa : Question → Bool, (O.withAnswers qa).Sound :=
  ⟨_, Oracle.sound_detAnswer hO⟩

/-! ## Well-foundedness of particular questions -/

/-- Answers that agree with determination. -/
def Oracle.Consistent (O : Oracle) (qa : Question → Bool) : Prop := ∀ r γ, O.Det r γ → qa r = γ

theorem Oracle.Sound.consistent (hO : O.Sound) : O.Consistent O.answer := fun _ _ h => hO.det h

theorem Oracle.consistent_detAnswer : O.Consistent O.detAnswer :=
  fun _ _ h => Oracle.detAnswer_eq h

/-- A question is well-founded when all answers that agree with determination give its definition
the same value. -/
theorem Oracle.WF.intro {q : Question}
    (h : ∀ qa, O.Consistent qa → O.rhsWith qa q = O.rhsWith O.detAnswer q) : O.WF q :=
  ⟨_, Oracle.Det.step fun qa hqa => h qa hqa⟩

/-- A question whose definition consults no answer is well-founded. -/
theorem Oracle.WF.leaf {q : Question} (h : ∀ qa qa' : Question → Bool,
    O.rhsWith qa q = O.rhsWith qa' q) : O.WF q :=
  Oracle.WF.intro fun qa _ => h qa _

/-- The well-founded question that a well-founded question consults: where changing the answer
of `r` changes the value of the definition of `q`, with answers that agree with determination. -/
theorem Oracle.Det.sub {q : Question} {β : Bool} (h : O.Det q β) {qa : Question → Bool}
    (hqa : O.Consistent qa) {r : Question} {qa' : Question → Bool}
    (hqa' : ∀ r', r' ≠ r → qa' r' = qa r') (hne : O.rhsWith qa' q ≠ O.rhsWith qa q) : O.WF r := by
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  apply Classical.byContradiction
  intro hr
  have hnr : ∀ γ, ¬ E r γ := fun γ e => hr ⟨γ, hE r γ e⟩
  have h1 := hs qa fun r' γ e => hqa r' γ (hE r' γ e)
  have h2 := hs qa' fun r' γ e => by
    have : r' ≠ r := fun e' => hnr γ (e' ▸ e)
    rw [hqa' r' this]; exact hqa r' γ (hE r' γ e)
  exact hne (h2.trans h1.symm)

theorem Oracle.WF.sub {q : Question} (h : O.WF q) {qa : Question → Bool}
    (hqa : O.Consistent qa) {r : Question} {qa' : Question → Bool}
    (hqa' : ∀ r', r' ≠ r → qa' r' = qa r') (hne : O.rhsWith qa' q ≠ O.rhsWith qa q) : O.WF r :=
  let ⟨_, hd⟩ := h; hd.sub hqa hqa' hne

open Classical in
/-- The answers `qa` with the answer of `r` flipped. -/
noncomputable def flipAt (qa : Question → Bool) (r : Question) (r' : Question) : Bool :=
  if r' = r then !qa r else qa r'

theorem flipAt_ne {qa : Question → Bool} {r : Question} : ∀ r', r' ≠ r → flipAt qa r r' = qa r' :=
  fun _ h => by simp [flipAt, h]

@[simp] theorem flipAt_self {qa : Question → Bool} {r : Question} : flipAt qa r r = !qa r := by
  simp [flipAt]

/-- A well-founded question consults well-founded questions: the answer of `r` matters to the
answer of `q`, given the answers of a sound oracle. -/
theorem Oracle.Sound.wf_sub (hO : O.Sound) {q : Question} (h : O.WF q) (r : Question)
    (hne : O.rhsWith (flipAt O.answer r) q ≠ O.rhsWith O.answer q) : O.WF r :=
  h.sub hO.consistent flipAt_ne hne

/-- Answers that agree with determination agree on a well-founded question. -/
theorem Oracle.WF.agree {r : Question} (h : O.WF r) {qa qa' : Question → Bool}
    (hqa : O.Consistent qa) (hqa' : O.Consistent qa') : qa r = qa' r :=
  let ⟨_, hd⟩ := h; (hqa _ _ hd).trans (hqa' _ _ hd).symm

/-- A question whose definition consults only the well-founded questions `ws` is well-founded:
`wf_of [w₁, …]` rewrites the answers of the questions of `w₁ : O.WF r₁`, … -/
macro "wf_of " "[" ws:term,* "]" : tactic => `(tactic|
  exact Oracle.WF.intro fun qa hqa => by
    simp only [Oracle.rhsWith]
    $[rw [(($ws : Oracle.WF _ _)).agree hqa Oracle.consistent_detAnswer]];*)

/-- Discharges the well-foundedness of a question whose definition consults no answer. -/
macro "wf_leaf" : tactic => `(tactic| exact Oracle.WF.leaf fun _ _ => rfl)

/-- A well-founded question has the answer of a sound oracle as its determined answer. -/
theorem Oracle.Sound.det_answer (hO : O.Sound) {q : Question} (hw : O.WF q) :
    O.Det q (O.answer q) :=
  let ⟨_, hd⟩ := hw; (hO.det hd).symm ▸ hd

theorem Oracle.Sound.det_true (hO : O.Sound) {q : Question} (hw : O.WF q)
    (h : O.answer q = true) : O.Det q true :=
  h ▸ hO.det_answer hw

/-! ## Well-foundedness of typing questions -/

/-- Answers that agree with determination give a determined question its answer. -/
theorem Oracle.Det.agree {r : Question} {β : Bool} (h : O.Det r β) {qa : Question → Bool}
    (hqa : O.Consistent qa) : qa r = β := hqa _ _ h


/-! ## Determination as an equation -/

/-- A determined question's definition gives its answer, with answers that agree with
determination. -/
theorem Oracle.Det.rhs {q : Question} {β : Bool} (h : O.Det q β) {qa : Question → Bool}
    (hqa : O.Consistent qa) : O.rhsWith qa q = β := by
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  exact hs qa fun r γ e => hqa r γ (hE r γ e)

theorem Oracle.det_iff {q : Question} {β : Bool} :
    O.Det q β ↔ ∀ qa, O.Consistent qa → O.rhsWith qa q = β :=
  ⟨fun h _ hqa => h.rhs hqa, fun h => Oracle.Det.step fun qa hqa => h qa hqa⟩

open Classical in
/-- The answers that determination gives, and those of `g` to the questions that aren't
well-founded. -/
noncomputable def Oracle.fill (O : Oracle) (g : Question → Bool) (r : Question) : Bool :=
  if O.Det r true then true else if O.Det r false then false else g r

theorem Oracle.consistent_fill (g : Question → Bool) : O.Consistent (O.fill g) := by
  intro r γ h
  unfold Oracle.fill
  cases γ
  · have hn : ¬ O.Det r true := fun h' => Bool.noConfusion (Oracle.Det.functional _ _ _ h h')
    simp [hn, h]
  · simp [h]

/-- Where `g` answers `false`, a `true` answer is a determined one. -/
theorem Oracle.fill_true {g : Question → Bool} {r : Question} (hg : g r = false) :
    O.fill g r = true ↔ O.Det r true := by
  unfold Oracle.fill
  by_cases h1 : O.Det r true
  · simp [h1]
  · by_cases h2 : O.Det r false <;> simp [h1, h2, hg]

/-- Where `g` answers `true`, a `true` answer is one that determination doesn't refute. -/
theorem Oracle.fill_true_of {g : Question → Bool} {r : Question} (hg : g r = true) :
    O.fill g r = true ↔ ¬ O.Det r false := by
  unfold Oracle.fill
  by_cases h1 : O.Det r true
  · have hn : ¬ O.Det r false := fun h' => Bool.noConfusion (Oracle.Det.functional _ _ _ h' h1)
    simp [h1, hn]
  · by_cases h2 : O.Det r false <;> simp [h1, h2, hg]

/-! ## The least answers -/

/-- The oracle with the least answers that agree with determination: `true` exactly where a
question is determined to hold. Evaluation with them finds a value only where every answers that
agree with determination find it (`Oracle.Consistent.low_ok`). -/
noncomputable def Oracle.low (O : Oracle) : Oracle := O.withAnswers (O.fill fun _ => false)

theorem Oracle.low_answer_true {q : Question} : O.low.answer q = true ↔ O.Det q true := by
  simp only [Oracle.low, Oracle.answer_withAnswers]
  exact Oracle.fill_true rfl

theorem Oracle.det_low {q : Question} {β : Bool} : O.low.Det q β ↔ O.Det q β := by
  simp only [Oracle.low, Oracle.det_withAnswers]

/-- The least answers are sound where the oracle is sound on the functions that aren't
questions. -/
theorem Oracle.SoundRest.low (hO : O.SoundRest) : O.low.Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.low, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.low, Oracle.det_withAnswers] at h
  have hc : O.Consistent (O.fill fun _ => false) := Oracle.consistent_fill _
  rw [hc q β h]
  exact (h.rhs hc).symm

theorem Oracle.Sound.low (hO : O.Sound) : O.low.Sound := hO.toSoundRest.low

theorem eval_with_withAnswers (qa qa' : Question → Bool) :
    eval_with (O.withAnswers qa) qa' = eval_with O qa' := by
  funext P g n env e; exact eval_with_wa n env e

theorem apply_with_withAnswers (qa qa' : Question → Bool) :
    apply_with (O.withAnswers qa) qa' = apply_with O qa' := by
  funext P g n f vs; exact apply_with_wa' n f vs

/-- Evaluation with the least answers is evaluation with them. -/
theorem eval_low : eval O.low = eval_with O (O.fill fun _ => false) := by
  rw [← eval_with_answer_eq, Oracle.low, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_low : apply O.low = apply_with O (O.fill fun _ => false) := by
  rw [← apply_with_answer_eq, Oracle.low, Oracle.answer_withAnswers, apply_with_withAnswers]

@[simp] theorem Oracle.low_value_eq : O.low.value_eq = O.value_eq := rfl
@[simp] theorem Oracle.low_values_eq : O.low.values_eq = O.values_eq := rfl
@[simp] theorem Oracle.low_set_contains : O.low.set_contains = O.set_contains := rfl
@[simp] theorem Oracle.low_subset : O.low.subset = O.subset := rfl
@[simp] theorem Oracle.low_bag_get : O.low.bag_get = O.bag_get := rfl
@[simp] theorem Oracle.low_sub_bag : O.low.sub_bag = O.sub_bag := rfl
@[simp] theorem Oracle.low_map_get : O.low.map_get = O.map_get := rfl
@[simp] theorem Oracle.low_same_entries : O.low.same_entries = O.same_entries := rfl
@[simp] theorem Oracle.low_resolve : O.low.resolve = O.resolve := rfl
@[simp] theorem Oracle.low_resolve_params : O.low.resolve_params = O.resolve_params := rfl
@[simp] theorem Oracle.low_resolve_all : O.low.resolve_all = O.resolve_all := rfl

theorem call_with_withAnswers (qa qa' : Question → Bool) :
    call_with (O.withAnswers qa) qa' = call_with O qa' := by
  funext P g n f tps tenv vs; exact call_with_wa' n f tps tenv vs

theorem call_low : call O.low = call_with O (O.fill fun _ => false) := by
  rw [← call_with_answer_eq, Oracle.low, Oracle.answer_withAnswers, call_with_withAnswers]

/-- Answers that agree with determination have `true` wherever the least answers do. -/
theorem Oracle.Consistent.above_fill {qa : Question → Bool} (hqa : O.Consistent qa) :
    ∀ q, O.fill (fun _ => false) q = true → qa q = true := fun q h =>
  hqa q true ((Oracle.fill_true rfl).mp h)

/-- The oracle with the most answers that agree with determination: `true` wherever a question
isn't determined not to hold. Every value that evaluation finds with answers that agree with
determination, it finds with them (`Oracle.Consistent.below_high`). -/
noncomputable def Oracle.high (O : Oracle) : Oracle := O.withAnswers (O.fill fun _ => true)

@[simp] theorem Oracle.high_value_eq : O.high.value_eq = O.value_eq := rfl
@[simp] theorem Oracle.high_values_eq : O.high.values_eq = O.values_eq := rfl
@[simp] theorem Oracle.high_set_contains : O.high.set_contains = O.set_contains := rfl
@[simp] theorem Oracle.high_subset : O.high.subset = O.subset := rfl
@[simp] theorem Oracle.high_bag_get : O.high.bag_get = O.bag_get := rfl
@[simp] theorem Oracle.high_sub_bag : O.high.sub_bag = O.sub_bag := rfl
@[simp] theorem Oracle.high_map_get : O.high.map_get = O.map_get := rfl
@[simp] theorem Oracle.high_same_entries : O.high.same_entries = O.same_entries := rfl
@[simp] theorem Oracle.high_resolve : O.high.resolve = O.resolve := rfl
@[simp] theorem Oracle.high_resolve_params : O.high.resolve_params = O.resolve_params := rfl
@[simp] theorem Oracle.high_resolve_all : O.high.resolve_all = O.resolve_all := rfl

theorem Oracle.SoundRest.high (hO : O.SoundRest) : O.high.Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.high, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.high, Oracle.det_withAnswers] at h
  have hc : O.Consistent (O.fill fun _ => true) := Oracle.consistent_fill _
  rw [hc q β h]
  exact (h.rhs hc).symm

theorem Oracle.Sound.high (hO : O.Sound) : O.high.Sound := hO.toSoundRest.high

theorem eval_high : eval O.high = eval_with O (O.fill fun _ => true) := by
  rw [← eval_with_answer_eq, Oracle.high, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_high : apply O.high = apply_with O (O.fill fun _ => true) := by
  rw [← apply_with_answer_eq, Oracle.high, Oracle.answer_withAnswers, apply_with_withAnswers]

/-- Answers that agree with determination have `true` only where the most answers do. -/
theorem Oracle.Consistent.below_high {qa : Question → Bool} (hqa : O.Consistent qa) :
    ∀ q, qa q = true → O.fill (fun _ => true) q = true := fun q h =>
  (Oracle.fill_true_of rfl).mpr fun hf => Bool.noConfusion ((hqa q false hf).symm.trans h)

/-- The answers that determination gives, filled where two defaults agree, agree. -/
theorem Oracle.fill_congr {g g' : Question → Bool} {q : Question} (h : g q = g' q) :
    O.fill g q = O.fill g' q := by
  unfold Oracle.fill; rw [h]

end Stainless.Semantics
