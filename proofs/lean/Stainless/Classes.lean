/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Founded

/-!
# Determination by answers that respect an equivalence of questions

The least equivalence relation of a relation (`Gen`), and determination by answers that respect
an equivalence of questions (`Oracle.DetC`), as in Inox. Where equivalent questions have the same
definitions under such answers, it gives equivalent questions one answer
(`Oracle.DetC.classFun`), and the same (`Oracle.DetC.inv`).
-/

namespace Stainless.Classes

/-- The least equivalence relation that holds where `R` does. -/
inductive Gen {α : Type} (R : α → α → Prop) : α → α → Prop
  | step {a b : α} : R a b → Gen R a b
  | symm {a b : α} : Gen R a b → Gen R b a
  | trans {a b c : α} : Gen R a b → Gen R b c → Gen R a c

end Stainless.Classes

namespace Stainless.Semantics

variable {O : Oracle} {S : Question → Question → Prop}

/-- Answers that answer equivalent questions alike. -/
def Respecting (S : Question → Question → Prop) (qa : Question → Bool) : Prop :=
  ∀ r r', S r r' → qa r = qa r'

/-- A relation that gives equivalent questions at most one answer. -/
def ClassFun (S : Question → Question → Prop) (E : Question → Bool → Prop) : Prop :=
  ∀ r r' γ γ', S r r' → E r γ → E r' γ' → γ = γ'

/-- `O.detStepC S D q β`: the definition of `q` gives `β` with all the answers that respect `S`
and agree with `D`. -/
def Oracle.detStepC (O : Oracle) (S : Question → Question → Prop) (D : Question → Bool → Prop)
    (q : Question) (β : Bool) : Prop :=
  ∀ qa, Respecting S qa → (∀ r γ, D r γ → qa r = γ) → O.rhsWith qa q = β

/-- A step of determination with answers that respect `S`, from a relation below `D`. -/
def Oracle.stepC (O : Oracle) (S : Question → Question → Prop) (D : Question → Bool → Prop)
    (q : Question) (β : Bool) : Prop :=
  ∃ E : Question → Bool → Prop, (∀ q β, E q β → D q β) ∧ ClassFun S E ∧ O.detStepC S E q β

/-- Determination with answers that respect `S`: the least relation closed under its steps. -/
def Oracle.DetC (O : Oracle) (S : Question → Question → Prop) (q : Question) (β : Bool) : Prop :=
  ∀ D : Question → Bool → Prop, (∀ q β, O.stepC S D q β → D q β) → D q β

theorem Oracle.stepC_mono {D D' : Question → Bool → Prop} (h : ∀ q β, D q β → D' q β)
    {q : Question} {β : Bool} : O.stepC S D q β → O.stepC S D' q β
  | ⟨E, hE, hf, hs⟩ => ⟨E, fun q β e => h q β (hE q β e), hf, hs⟩

theorem Oracle.DetC.induct (M : Question → Bool → Prop) (hM : ∀ q β, O.stepC S M q β → M q β)
    {q : Question} {β : Bool} (h : O.DetC S q β) : M q β :=
  h M hM

theorem Oracle.DetC.closed {q : Question} {β : Bool} (h : O.stepC S (O.DetC S) q β) :
    O.DetC S q β :=
  fun D hD => hD q β (by
    obtain ⟨E, hE, hf, hs⟩ := h
    exact ⟨E, fun r γ e => hE r γ e D hD, hf, hs⟩)

theorem Oracle.DetC.unfold {q : Question} {β : Bool} (h : O.DetC S q β) :
    O.stepC S (O.DetC S) q β :=
  Oracle.DetC.induct (O.stepC S (O.DetC S))
    (fun _ _ hs => Oracle.stepC_mono (fun _ _ => Oracle.DetC.closed) hs) h

/-- A question whose definition is that of a determined question, with all answers, is determined
alike. -/
theorem Oracle.DetC.of_rhs {q q' : Question} {β : Bool} (h : O.DetC S q β)
    (e : ∀ qa, O.rhsWith qa q' = O.rhsWith qa q) : O.DetC S q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => (e qa).trans (hs qa hr he)⟩

/-- A question whose definition is `true` wherever that of a question determined `true` is, is
determined `true`. -/
theorem Oracle.DetC.of_rhs_true {q q' : Question} (h : O.DetC S q true)
    (e : ∀ qa, O.rhsWith qa q = true → O.rhsWith qa q' = true) : O.DetC S q' true :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hr he => e qa (hs qa hr he)⟩

section
variable (hS : Equivalence S)
  (hrhs : ∀ q q' qa, S q q' → Respecting S qa → O.rhsWith qa q = O.rhsWith qa q')
include hrhs

/-- Determination with answers that respect `S` is the same for equivalent questions. -/
theorem Oracle.DetC.inv {q q' : Question} {β : Bool} (h : O.DetC S q β) (hq : S q q') :
    O.DetC S q' β :=
  let ⟨E, hE, hf, hs⟩ := h.unfold
  Oracle.DetC.closed ⟨E, hE, hf, fun qa hqa he => (hrhs q q' qa hq hqa).symm.trans (hs qa hqa he)⟩

include hS

open Classical in
/-- Answers that respect `S` and agree with `E`, then with `E'`, on the classes of their
questions. -/
noncomputable def classAnswers (S : Question → Question → Prop) (E E' : Question → Bool → Prop)
    (r : Question) : Bool :=
  if h : ∃ r0 β, S r0 r ∧ E r0 β then (Classical.choose (Classical.choose_spec h))
  else if h' : ∃ r0 β, S r0 r ∧ E' r0 β then (Classical.choose (Classical.choose_spec h'))
  else false

omit hrhs in
theorem classAnswers_spec {E E' : Question → Bool → Prop} (hE : ClassFun S E)
    (hE' : ClassFun S E')
    (hx : ∀ r r' β γ, S r r' → E r β → E' r' γ → β = γ) :
    Respecting S (classAnswers S E E') ∧ (∀ r β, E r β → classAnswers S E E' r = β) ∧
      (∀ r γ, E' r γ → classAnswers S E E' r = γ) := by
  -- The answer of a question is that of any question of its class in `E`, else in `E'`.
  have key : ∀ r, (∀ r0 β, S r0 r → E r0 β → classAnswers S E E' r = β) ∧
      ((¬∃ r0 β, S r0 r ∧ E r0 β) → ∀ r0 γ, S r0 r → E' r0 γ → classAnswers S E E' r = γ) ∧
      (∀ r0 γ, S r0 r → E' r0 γ → classAnswers S E E' r = γ) := by
    intro r
    have h1 : ∀ r0 β, S r0 r → E r0 β → classAnswers S E E' r = β := by
      intro r0 β hr he
      have h : ∃ r0 β, S r0 r ∧ E r0 β := ⟨r0, β, hr, he⟩
      unfold classAnswers
      rw [dif_pos h]
      obtain ⟨hs, he'⟩ := Classical.choose_spec (Classical.choose_spec h)
      exact hE _ _ _ _ (hS.trans hs (hS.symm hr)) he' he
    have h2 : (¬∃ r0 β, S r0 r ∧ E r0 β) → ∀ r0 γ, S r0 r → E' r0 γ →
        classAnswers S E E' r = γ := by
      intro hn r0 γ hr he
      have h' : ∃ r0 γ, S r0 r ∧ E' r0 γ := ⟨r0, γ, hr, he⟩
      unfold classAnswers
      rw [dif_neg hn, dif_pos h']
      obtain ⟨hs, he'⟩ := Classical.choose_spec (Classical.choose_spec h')
      exact hE' _ _ _ _ (hS.trans hs (hS.symm hr)) he' he
    refine ⟨h1, h2, fun r0 γ hr he => ?_⟩
    by_cases hn : ∃ r0 β, S r0 r ∧ E r0 β
    · obtain ⟨r1, β, hr1, he1⟩ := hn
      rw [h1 r1 β hr1 he1]
      exact hx r1 r0 β γ (hS.trans hr1 (hS.symm hr)) he1 he
    · exact h2 hn r0 γ hr he
  refine ⟨fun r r' hr => ?_, fun r β he => (key r).1 r β (hS.refl r) he,
    fun r γ he => (key r).2.2 r γ (hS.refl r) he⟩
  by_cases hn : ∃ r0 β, S r0 r ∧ E r0 β
  · obtain ⟨r0, β, hr0, he⟩ := hn
    rw [(key r).1 r0 β hr0 he, (key r').1 r0 β (hS.trans hr0 hr) he]
  · by_cases hn' : ∃ r0 γ, S r0 r ∧ E' r0 γ
    · obtain ⟨r0, γ, hr0, he⟩ := hn'
      have hn2 : ¬∃ r0 β, S r0 r' ∧ E r0 β := fun ⟨r1, β, h1, h2⟩ =>
        hn ⟨r1, β, hS.trans h1 (hS.symm hr), h2⟩
      rw [(key r).2.1 hn r0 γ hr0 he, (key r').2.1 hn2 r0 γ (hS.trans hr0 hr) he]
    · have hn2 : ¬∃ r0 β, S r0 r' ∧ E r0 β := fun ⟨r1, β, h1, h2⟩ =>
        hn ⟨r1, β, hS.trans h1 (hS.symm hr), h2⟩
      have hn2' : ¬∃ r0 γ, S r0 r' ∧ E' r0 γ := fun ⟨r1, γ, h1, h2⟩ =>
        hn' ⟨r1, γ, hS.trans h1 (hS.symm hr), h2⟩
      unfold classAnswers
      rw [dif_neg hn, dif_neg hn', dif_neg hn2, dif_neg hn2']

/-- Determination with answers that respect `S` gives equivalent questions one answer. -/
theorem Oracle.DetC.classFun {q q' : Question} {β γ : Bool} (h : O.DetC S q β) (hq : S q q')
    (h' : O.DetC S q' γ) : β = γ := by
  have := Oracle.DetC.induct (S := S)
    (fun q β => O.DetC S q β ∧ ∀ q' γ, S q q' → O.DetC S q' γ → β = γ) ?_ h
  · exact this.2 q' γ hq h'
  rintro q β ⟨E, hE, hf, hs⟩
  refine ⟨Oracle.DetC.closed ⟨E, fun r γ e => (hE r γ e).1, hf, hs⟩, fun q' γ hq h' => ?_⟩
  obtain ⟨E', hE', hf', hs'⟩ := h'.unfold
  obtain ⟨hres, hl, hr⟩ := classAnswers_spec hS hf hf'
    (fun r r' β γ hrr e e' => (hE r β e).2 r' γ hrr (hE' r' γ e'))
  exact (hs _ hres hl).symm.trans ((hrhs q q' _ hq hres).trans (hs' _ hres hr))

end

end Stainless.Semantics
