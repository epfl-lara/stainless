/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Respects.Basic

/-!
# Determination with answers that answer the assumptions of a class alike

Guarded evaluation reads the oracle's answers to the assumptions of propositions, which the
semantics gives alike to all the propositions of a class. Typing is determination with answers
that do so (`Oracle.DetA`, `Oracle.DetC` with the classes of assumptions `SA`): what
determination determines, it determines too (`Oracle.Det.detA`), and it gives equivalent
questions the same answers (`det_respects`). The least answers that agree with it
(`Oracle.lowA`) answer the assumptions of a class alike, and are sound.
-/

namespace Stainless.Semantics
open Stainless.Equivalent

variable {O : Oracle}

/-- Determination with answers that answer the assumptions of a class alike. -/
abbrev Oracle.DetA (O : Oracle) (q : Question) (β : Bool) : Prop := O.DetC SA q β

theorem rhs_sa' : ∀ q q' qa, SA q q' → Respecting SA qa → O.rhsWith qa q = O.rhsWith qa q' :=
  fun q q' qa h _ => rhs_sa q q' qa h

theorem Oracle.DetA.classFun {q q' : Question} {β γ : Bool} (h : O.DetA q β) (hq : SA q q')
    (h' : O.DetA q' γ) : β = γ :=
  Oracle.DetC.classFun sa_equivalence rhs_sa' h hq h'

/-- Determination gives a question at most one answer. -/
theorem Oracle.DetA.functional : Functional O.DetA :=
  fun _ _ _ h h' => h.classFun (.inl rfl) h'

theorem Oracle.DetA.inv {q q' : Question} {β : Bool} (h : O.DetA q β) (hq : SA q q') :
    O.DetA q' β :=
  Oracle.DetC.inv rhs_sa' h hq

/-- Answers that agree with determination. -/
def Oracle.ConsistentA (O : Oracle) (qa : Question → Bool) : Prop :=
  ∀ r γ, O.DetA r γ → qa r = γ

/-- A question whose definition gives its answer with all the answers that agree with
determination. -/
theorem Oracle.DetA.step {q : Question} {β : Bool}
    (h : ∀ qa, O.ConsistentA qa → O.rhsWith qa q = β) : O.DetA q β :=
  Oracle.DetC.closed ⟨O.DetA, fun _ _ e => e, fun _ _ _ _ hr e e' => e.classFun hr e',
    fun qa _ he => h qa he⟩

/-- A question whose definition gives its answer without consulting any. -/
theorem Oracle.DetA.leaf {q : Question} {β : Bool} (h : O.detStep (fun _ _ => False) q β) :
    O.DetA q β :=
  Oracle.DetA.step fun qa _ => h qa fun _ _ e => e.elim

theorem Oracle.DetA.of_rhs {q q' : Question} {β : Bool} (h : O.DetA q β)
    (e : ∀ qa, O.rhsWith qa q' = O.rhsWith qa q) : O.DetA q' β :=
  Oracle.DetC.of_rhs h e

theorem Oracle.DetA.induct (M : Question → Bool → Prop)
    (hM : ∀ q β, O.stepC SA M q β → M q β) {q : Question} {β : Bool} (h : O.DetA q β) : M q β :=
  Oracle.DetC.induct M hM h

/-- What determination determines, determination with answers that answer the assumptions of a
class alike determines. -/
theorem Oracle.Det.detA {q : Question} {β : Bool} (h : O.Det q β) : O.DetA q β :=
  Oracle.Det.induct O.DetA (fun _ _ ⟨E, hE, _, hs⟩ =>
    Oracle.DetC.closed ⟨E, hE, fun r r' γ γ' hr e e' => (hE r γ e).classFun hr (hE r' γ' e'),
      fun qa _ he => hs qa he⟩) h

/-- Answers that answer the assumptions of a class alike and agree with determination give a
determined question its answer. -/
theorem Oracle.DetA.rhs {q : Question} {β : Bool} (h : O.DetA q β) {qa : Question → Bool}
    (hqa : O.ConsistentA qa) (hr : Respecting SA qa) : O.rhsWith qa q = β := by
  obtain ⟨E, hE, _, hs⟩ := h.unfold
  exact hs qa hr fun r γ e => hqa r γ (hE r γ e)

theorem Oracle.DetA.agree {r : Question} {β : Bool} (h : O.DetA r β) {qa : Question → Bool}
    (hqa : O.ConsistentA qa) : qa r = β := hqa _ _ h

/-- The answers that determination gives, and `false` to the questions that it doesn't answer. -/
noncomputable def Oracle.detAnswerA (O : Oracle) (q : Question) : Bool :=
  open Classical in
  if h : ∃ β, O.DetA q β then h.choose else false

theorem Oracle.detAnswerA_eq {q : Question} {β : Bool} (h : O.DetA q β) :
    O.detAnswerA q = β := by
  have he : ∃ β, O.DetA q β := ⟨β, h⟩
  unfold Oracle.detAnswerA; rw [dite_eq_left_of_eq_true (eq_true he)]
  exact Oracle.DetA.functional _ _ _ he.choose_spec h

theorem Oracle.consistent_detAnswerA : O.ConsistentA O.detAnswerA :=
  fun _ _ h => Oracle.detAnswerA_eq h

/-! ## Answers filled where determination doesn't answer -/

open Classical in
/-- The answers that determination gives, and those of `g` elsewhere. -/
noncomputable def Oracle.fillA (O : Oracle) (g : Question → Bool) (r : Question) : Bool :=
  if O.DetA r true then true else if O.DetA r false then false else g r

theorem Oracle.consistent_fillA (g : Question → Bool) : O.ConsistentA (O.fillA g) := by
  intro r γ h
  unfold Oracle.fillA
  cases γ
  · have hn : ¬ O.DetA r true := fun h' => Bool.noConfusion (Oracle.DetA.functional _ _ _ h h')
    simp [hn, h]
  · simp [h]

/-- Filled with answers that answer the assumptions of a class alike, they do too. -/
theorem Oracle.respecting_fillA {g : Question → Bool} (hg : Respecting SA g) :
    Respecting SA (O.fillA g) := by
  intro r r' hr
  unfold Oracle.fillA
  have e : ∀ β, O.DetA r β ↔ O.DetA r' β := fun β =>
    ⟨fun h => h.inv hr, fun h => h.inv (sa_equivalence.symm hr)⟩
  simp only [hg r r' hr]
  by_cases h1 : O.DetA r true
  · simp [h1, (e true).1 h1]
  · by_cases h2 : O.DetA r false
    · simp [h1, h2, (e false).1 h2, mt (e true).2 h1]
    · simp [h1, h2, mt (e true).2 h1, mt (e false).2 h2]

/-- Answers alike on the assumptions of each kind answer the assumptions of a class alike. -/
theorem respecting_of_qa {g : Question → Bool} (hg : ∀ r r', QA r r' → g r = g r') :
    Respecting SA g := fun r r' h => by
  rcases h with rfl | h
  · rfl
  · exact hg r r' h

theorem Oracle.fillA_true {g : Question → Bool} {r : Question} (hg : g r = false) :
    O.fillA g r = true ↔ O.DetA r true := by
  unfold Oracle.fillA
  by_cases h1 : O.DetA r true
  · simp [h1]
  · by_cases h2 : O.DetA r false <;> simp [h1, h2, hg]

theorem Oracle.fillA_true_of {g : Question → Bool} {r : Question} (hg : g r = true) :
    O.fillA g r = true ↔ ¬ O.DetA r false := by
  unfold Oracle.fillA
  by_cases h1 : O.DetA r true
  · have hn : ¬ O.DetA r false := fun h' => Bool.noConfusion (Oracle.DetA.functional _ _ _ h' h1)
    simp [h1, hn]
  · by_cases h2 : O.DetA r false <;> simp [h1, h2, hg]

theorem Oracle.fillA_congr {g g' : Question → Bool} {q : Question} (h : g q = g' q) :
    O.fillA g q = O.fillA g' q := by
  unfold Oracle.fillA; rw [h]

theorem Oracle.ConsistentA.above_fill {qa : Question → Bool} (hqa : O.ConsistentA qa) :
    ∀ q, O.fillA (fun _ => false) q = true → qa q = true := fun q h =>
  hqa q true ((Oracle.fillA_true rfl).mp h)

theorem Oracle.ConsistentA.below_high {qa : Question → Bool} (hqa : O.ConsistentA qa) :
    ∀ q, qa q = true → O.fillA (fun _ => true) q = true := fun q h =>
  (Oracle.fillA_true_of rfl).mpr fun hf => Bool.noConfusion ((hqa q false hf).symm.trans h)

/-! ## The least and the most answers -/

/-- The oracle with the least answers that agree with determination. -/
noncomputable def Oracle.lowA (O : Oracle) : Oracle := O.withAnswers (O.fillA fun _ => false)

/-- The oracle with the most answers that agree with determination. -/
noncomputable def Oracle.highA (O : Oracle) : Oracle := O.withAnswers (O.fillA fun _ => true)

theorem Oracle.lowA_answer_true {q : Question} : O.lowA.answer q = true ↔ O.DetA q true := by
  simp only [Oracle.lowA, Oracle.answer_withAnswers]
  exact Oracle.fillA_true rfl

theorem Oracle.SoundRest.lowA (hO : O.SoundRest) : O.lowA.Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.lowA, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.lowA, Oracle.det_withAnswers] at h
  have h := h.detA
  rw [Oracle.consistent_fillA _ q β h]
  exact (h.rhs (Oracle.consistent_fillA _) (Oracle.respecting_fillA fun _ _ _ => rfl)).symm

theorem Oracle.Sound.lowA (hO : O.Sound) : O.lowA.Sound := hO.toSoundRest.lowA

theorem Oracle.SoundRest.highA (hO : O.SoundRest) : O.highA.Sound := by
  refine Oracle.Sound.of_answer (Oracle.soundRest_withAnswers hO _) ?_
  intro q hq
  rw [Oracle.highA, Oracle.answer_withAnswers, Oracle.rhsWith_withAnswers]
  obtain ⟨β, h⟩ := hq
  rw [Oracle.highA, Oracle.det_withAnswers] at h
  have h := h.detA
  rw [Oracle.consistent_fillA _ q β h]
  exact (h.rhs (Oracle.consistent_fillA _) (Oracle.respecting_fillA fun _ _ _ => rfl)).symm

theorem Oracle.Sound.highA (hO : O.Sound) : O.highA.Sound := hO.toSoundRest.highA

theorem eval_lowA : eval O.lowA = eval_with O (O.fillA fun _ => false) := by
  rw [← eval_with_answer_eq, Oracle.lowA, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_lowA : apply O.lowA = apply_with O (O.fillA fun _ => false) := by
  rw [← apply_with_answer_eq, Oracle.lowA, Oracle.answer_withAnswers, apply_with_withAnswers]

theorem call_lowA : call O.lowA = call_with O (O.fillA fun _ => false) := by
  rw [← call_with_answer_eq, Oracle.lowA, Oracle.answer_withAnswers, call_with_withAnswers]

theorem eval_highA : eval O.highA = eval_with O (O.fillA fun _ => true) := by
  rw [← eval_with_answer_eq, Oracle.highA, Oracle.answer_withAnswers, eval_with_withAnswers]

theorem apply_highA : apply O.highA = apply_with O (O.fillA fun _ => true) := by
  rw [← apply_with_answer_eq, Oracle.highA, Oracle.answer_withAnswers, apply_with_withAnswers]

/-! ## Guarded evaluation with the least, consistent and most answers

Guarded evaluation that returns with some answers returns alike with answers that hold of more
assumptions: from the least answers to answers that agree with determination, and from these to
the most answers. -/

section
variable {qa : Question → Bool} (hqa : O.ConsistentA qa)
include hqa

theorem Oracle.ConsistentA.low_le : (∀ P env p,
    O.fillA (fun _ => false) (.assumption_holds P env p) = true →
      qa (.assumption_holds P env p) = true) ∧
    (∀ P env p, O.fillA (fun _ => false) (.assumption_fails P env p) = true →
      qa (.assumption_fails P env p) = true) :=
  ⟨fun _ _ _ h => hqa.above_fill _ h, fun _ _ _ h => hqa.above_fill _ h⟩

theorem Oracle.ConsistentA.le_high : (∀ P env p, qa (.assumption_holds P env p) = true →
      O.fillA (fun _ => true) (.assumption_holds P env p) = true) ∧
    (∀ P env p, qa (.assumption_fails P env p) = true →
      O.fillA (fun _ => true) (.assumption_fails P env p) = true) :=
  ⟨fun _ _ _ h => hqa.below_high _ h, fun _ _ _ h => hqa.below_high _ h⟩

theorem Oracle.ConsistentA.eval_low {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval O.lowA P true n env e = .Ok v) : eval_with O qa P true n env e = .Ok v := by
  rw [eval_lowA] at h; exact eval_with_guard_mono hqa.low_le.1 hqa.low_le.2 h

theorem Oracle.ConsistentA.eval_high {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval_with O qa P true n env e = .Ok v) : eval O.highA P true n env e = .Ok v := by
  rw [eval_highA]; exact eval_with_guard_mono hqa.le_high.1 hqa.le_high.2 h

theorem Oracle.ConsistentA.apply_low {P : Program} {n : Int} {f : Value} {vs : List Value}
    {v : Value} (h : apply O.lowA P true n f vs = .Ok v) :
    apply_with O qa P true n f vs = .Ok v := by
  rw [apply_lowA] at h; exact apply_with_guard_mono hqa.low_le.1 hqa.low_le.2 h

theorem Oracle.ConsistentA.apply_high {P : Program} {n : Int} {f : Value} {vs : List Value}
    {v : Value} (h : apply_with O qa P true n f vs = .Ok v) :
    apply O.highA P true n f vs = .Ok v := by
  rw [apply_highA]; exact apply_with_guard_mono hqa.le_high.1 hqa.le_high.2 h

end

theorem eval_lowA_highA {P : Program} {n : Int} {env : Env} {e : Expr} {v : Value}
    (h : eval O.lowA P true n env e = .Ok v) : eval O.highA P true n env e = .Ok v :=
  (Oracle.consistent_fillA (fun _ => false)).eval_high
    ((Oracle.consistent_fillA (fun _ => false)).eval_low h)

theorem apply_lowA_highA {P : Program} {n : Int} {f : Value} {vs : List Value} {v : Value}
    (h : apply O.lowA P true n f vs = .Ok v) : apply O.highA P true n f vs = .Ok v :=
  (Oracle.consistent_fillA (fun _ => false)).apply_high
    ((Oracle.consistent_fillA (fun _ => false)).apply_low h)

@[simp] theorem Oracle.lowA_value_eq : O.lowA.value_eq = O.value_eq := rfl
@[simp] theorem Oracle.lowA_values_eq : O.lowA.values_eq = O.values_eq := rfl
@[simp] theorem Oracle.lowA_set_contains : O.lowA.set_contains = O.set_contains := rfl
@[simp] theorem Oracle.lowA_subset : O.lowA.subset = O.subset := rfl
@[simp] theorem Oracle.lowA_bag_get : O.lowA.bag_get = O.bag_get := rfl
@[simp] theorem Oracle.lowA_sub_bag : O.lowA.sub_bag = O.sub_bag := rfl
@[simp] theorem Oracle.lowA_map_get : O.lowA.map_get = O.map_get := rfl
@[simp] theorem Oracle.lowA_same_entries : O.lowA.same_entries = O.same_entries := rfl
@[simp] theorem Oracle.lowA_resolve : O.lowA.resolve = O.resolve := rfl
@[simp] theorem Oracle.lowA_resolve_params : O.lowA.resolve_params = O.resolve_params := rfl
@[simp] theorem Oracle.lowA_resolve_all : O.lowA.resolve_all = O.resolve_all := rfl
@[simp] theorem Oracle.highA_value_eq : O.highA.value_eq = O.value_eq := rfl
@[simp] theorem Oracle.highA_values_eq : O.highA.values_eq = O.values_eq := rfl
@[simp] theorem Oracle.highA_set_contains : O.highA.set_contains = O.set_contains := rfl
@[simp] theorem Oracle.highA_subset : O.highA.subset = O.subset := rfl
@[simp] theorem Oracle.highA_bag_get : O.highA.bag_get = O.bag_get := rfl
@[simp] theorem Oracle.highA_sub_bag : O.highA.sub_bag = O.sub_bag := rfl
@[simp] theorem Oracle.highA_map_get : O.highA.map_get = O.map_get := rfl
@[simp] theorem Oracle.highA_same_entries : O.highA.same_entries = O.same_entries := rfl
@[simp] theorem Oracle.highA_resolve : O.highA.resolve = O.resolve := rfl
@[simp] theorem Oracle.highA_resolve_params : O.highA.resolve_params = O.resolve_params := rfl
@[simp] theorem Oracle.highA_resolve_all : O.highA.resolve_all = O.resolve_all := rfl

end Stainless.Semantics
