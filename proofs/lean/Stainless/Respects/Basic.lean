/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Equivalent
import Stainless.Founded

/-!
# Equivalent questions

Two questions of types or truth are equivalent (`QE`) when they ask the same of equivalent
values, at types or expressions that match, in environments that give equivalent values to the
variables that the match pairs. Shapes ignore the values of variables, so equivalent questions
of shapes are at the same types. Determination gives equivalent questions the same answers
(`det_of_sim`) where the definition of each question simulates that of an equivalent one
(`Sim`): with answers that are ordered on equivalent questions, one way on those that the
definition consults positively and the other way on those that it consults negatively, the
definitions are ordered alike.

Evaluation asks no question, so it respects equivalent values where the functions of the oracle
that aren't questions do (`RespectsValues`).
-/

namespace Stainless.Equivalent
open Stainless.Semantics

/-- The functions of the oracle that aren't questions give the same answers on equivalent
values. -/
structure RespectsValues (O : Oracle) : Prop where
  value_eq : ∀ (P : Program) (fuel : Int) (a b a2 b2 : Value),
    respects_value_eq O P fuel a b a2 b2 = true
  set_contains : ∀ (P : Program) (fuel : Int) (xs : List Value) (v : Value) (ys : List Value)
    (w : Value), respects_set_contains O P fuel xs v ys w = true
  subset : ∀ (P : Program) (fuel : Int) (xs ys xs2 ys2 : List Value),
    respects_subset O P fuel xs ys xs2 ys2 = true
  bag_get : ∀ (P : Program) (fuel : Int) (xs : List BagEntry) (v : Value) (ys : List BagEntry)
    (w : Value), respects_bag_get O P fuel xs v ys w = true
  map_get : ∀ (P : Program) (fuel : Int) (xs : List MapEntry) (k d : Value) (ys : List MapEntry)
    (l e : Value), respects_map_get O P fuel xs k d ys l e = true

theorem Oracle.Respects.values {O : Oracle} (h : O.Respects) : RespectsValues O :=
  ⟨h.value_eq, h.set_contains, h.subset, h.bag_get, h.map_get⟩

/-- The oracle with constant answers to the questions. -/
def mute (O : Oracle) : Oracle := O.withAnswers fun _ => false

set_option smartUnfolding false in
theorem eval_mute (O : Oracle) : eval (mute O) = eval O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem apply_mute (O : Oracle) : apply (mute O) = apply O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem call_mute (O : Oracle) : call (mute O) = call O := by
  with_unfolding_all rfl

set_option smartUnfolding false in
theorem RespectsValues.mute {O : Oracle} (h : RespectsValues O) : (mute O).Respects := by
  cases h
  constructor <;> first
    | with_unfolding_all assumption
    | (intros; simp [respects_has_type, Stainless.Equivalent.mute, Oracle.withAnswers])

section
variable {O : Oracle} {P : Program}

/-- Evaluation gives equivalent results to two expressions that match, in environments that give
equivalent values to the variables that the match pairs. -/
theorem eval_rr (hV : RespectsValues O) (n : Int) {e f : Expr} {rho : List IdPair}
    {v1 v2 : List Binding} (tys : List TypeBinding) (h : G rho v1 v2 (pair_expr rho e f)) :
    RR EV (eval O P n (.Env tys v1) e) (eval O P n (.Env tys v2) f) := by
  have := eval_respects_k (P := P) hV.mute _ n (Nat.le_refl _) e f rho v1 v2 tys h
  rwa [eval_mute] at this

theorem apply_rr' (hV : RespectsValues O) (n : Int) {f g : Value} {vs ws : List Value}
    (hf : EV f g) (hv : EVs vs ws) : RR EV (apply O P n f vs) (apply O P n g ws) := by
  have := (eqr_iff _ _).1 (apply_respects (P := P) hV.mute n hf hv)
  rwa [apply_mute] at this

theorem call_rr' (hV : RespectsValues O) (n : Int) (f : Id) (tps : List Ty)
    (tenv : List TypeBinding) {vs ws : List Value} (hv : EVs vs ws) :
    RR EV (call O P n f tps tenv vs) (call O P n f tps tenv ws) := by
  have := (eqr_iff _ _).1 (call_respects (P := P) hV.mute n f tps tenv hv)
  rwa [call_mute] at this

end

/-! ## Equivalent questions -/

/-- The types match, where the environments give equivalent values to the variables that the
match pairs. -/
def GT (v1 v2 : List Binding) (t u : Ty) : Prop := ∃ rho, G rho v1 v2 (pair_type rho t u)
def GTs (v1 v2 : List Binding) (ts us : List Ty) : Prop :=
  ∃ rho, G rho v1 v2 (pair_types rho ts us)
def GPs (v1 v2 : List Binding) (ps qs : List Param) : Prop :=
  ∃ rho, G rho v1 v2 (pair_params rho ps qs)
/-- The parameters match, and so do the types under them. -/
def GPT (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2 (join_pairs (pair_params rho ps qs) (pair_type (bind_pairs ps qs rho) t u))
/-- The parameters match, and so do the types under them, each parameter bound for the next
ones. -/
def GST (v1 v2 : List Binding) (ps qs : List Param) (t u : Ty) : Prop :=
  ∃ rho, G rho v1 v2
    (join_pairs (pair_params rho ps qs) (pair_type (bind_pairs_seq ps qs rho) t u))
def GE (v1 v2 : List Binding) (e f : Expr) : Prop := ∃ rho, G rho v1 v2 (pair_expr rho e f)

/-- Equivalent questions. -/
def QE : Question → Question → Prop
  | .has_type P (.Env tys v1) v t, .has_type P' (.Env tys' v2) w u =>
    P = P' ∧ tys = tys' ∧ EV v w ∧ GT v1 v2 t u
  | .holds P (.Env tys v1) e, .holds P' (.Env tys' v2) f => P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .invariant_holds P f args tenv v, .invariant_holds P' f' args' tenv' w =>
    P = P' ∧ f = f' ∧ args = args' ∧ tenv = tenv' ∧ EV v w
  | .function_has_type P (.Env tys v1) f from_ to, .function_has_type P' (.Env tys' v2) g from' to' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GTs v1 v2 from_ from' ∧ GT v1 v2 to to'
  | .pi_has_type P (.Env tys v1) f ps to, .pi_has_type P' (.Env tys' v2) g qs to' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GPT v1 v2 ps qs to to'
  | .function_terminates P (.Env tys v1) f from_, .function_terminates P' (.Env tys' v2) g from' =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GTs v1 v2 from_ from'
  | .pi_terminates P (.Env tys v1) f ps, .pi_terminates P' (.Env tys' v2) g qs =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ GPs v1 v2 ps qs
  | .sigma_has_type P (.Env tys v1) vs ps to, .sigma_has_type P' (.Env tys' v2) ws qs to' =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GST v1 v2 ps qs to to'
  | .have_types P (.Env tys v1) vs ts, .have_types P' (.Env tys' v2) ws us =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GTs v1 v2 ts us
  | .params_have_types P (.Env tys v1) vs ps, .params_have_types P' (.Env tys' v2) ws qs =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GPs v1 v2 ps qs
  | .all_have_type P (.Env tys v1) vs t, .all_have_type P' (.Env tys' v2) ws u =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ GT v1 v2 t u
  | .bag_has_type P (.Env tys v1) xs t, .bag_has_type P' (.Env tys' v2) ys u =>
    P = P' ∧ tys = tys' ∧ EB xs ys ∧ GT v1 v2 t u
  | .map_has_type P (.Env tys v1) xs t u, .map_has_type P' (.Env tys' v2) ys t' u' =>
    P = P' ∧ tys = tys' ∧ EM xs ys ∧ GT v1 v2 t t' ∧ GT v1 v2 u u'
  | .prop_holds P (.Env tys v1) e, .prop_holds P' (.Env tys' v2) f =>
    P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .prop_fails P (.Env tys v1) e, .prop_fails P' (.Env tys' v2) f =>
    P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .fails P (.Env tys v1) e, .fails P' (.Env tys' v2) f => P = P' ∧ tys = tys' ∧ GE v1 v2 e f
  | .ext_equal P a b, .ext_equal P' a' b' => P = P' ∧ EV a a' ∧ EV b b'
  | .has_shape P (.Env tys _) v t, .has_shape P' (.Env tys' _) w u =>
    P = P' ∧ tys = tys' ∧ EV v w ∧ t = u
  | .function_has_shape P (.Env tys _) f ts t, .function_has_shape P' (.Env tys' _) g us u =>
    P = P' ∧ tys = tys' ∧ EV f g ∧ ts = us ∧ t = u
  | .have_shapes P (.Env tys _) vs ts, .have_shapes P' (.Env tys' _) ws us =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ ts = us
  | .all_have_shape P (.Env tys _) vs t, .all_have_shape P' (.Env tys' _) ws u =>
    P = P' ∧ tys = tys' ∧ EVs vs ws ∧ t = u
  | .bag_has_shape P (.Env tys _) xs t, .bag_has_shape P' (.Env tys' _) ys u =>
    P = P' ∧ tys = tys' ∧ EB xs ys ∧ t = u
  | .map_has_shape P (.Env tys _) xs t u, .map_has_shape P' (.Env tys' _) ys t' u' =>
    P = P' ∧ tys = tys' ∧ EM xs ys ∧ t = t' ∧ u = u'
  | _, _ => False

/-! ## Simulation -/

/-- An order on answers, in one direction or the other. -/
def Imp (d : Bool) (a b : Bool) : Prop :=
  if d then (a = true → b = true) else (b = true → a = true)

/-- The definition of `q` simulates that of `q'`: with answers ordered on equivalent questions,
in the direction `d` on those of polarity `pol` and in the other on the others, the definitions
are ordered in the direction `d`. -/
def Sim (O : Oracle) (pol : Question → Bool) (q q' : Question) : Prop :=
  ∀ (d : Bool) (qa qa' : Question → Bool),
    (∀ r r', QE r r' → Imp (d == pol r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa q) (O.rhsWith qa' q')

open Classical in
/-- The answers of `E`, and those of `g` to the questions that `E` doesn't answer. -/
noncomputable def fillE (E : Question → Bool → Prop) (g : Question → Bool) (r : Question) :
    Bool :=
  if E r true then true else if E r false then false else g r

theorem fillE_agrees {E : Question → Bool → Prop} (hf : Functional E) (g : Question → Bool) :
    ∀ r γ, E r γ → fillE E g r = γ := by
  intro r γ h
  unfold fillE
  cases γ
  · have hn : ¬ E r true := fun h' => Bool.noConfusion (hf _ _ _ h h')
    simp [hn, h]
  · simp [h]

theorem fillE_true {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = false) (h : fillE E g r = true) : E r true := by
  unfold fillE at h
  by_cases h1 : E r true
  · exact h1
  · by_cases h2 : E r false <;> simp [h1, h2, hg] at h

theorem fillE_of_not {E : Question → Bool → Prop} {g : Question → Bool} {r : Question}
    (hg : g r = true) (h : ¬ E r false) : fillE E g r = true := by
  unfold fillE
  by_cases h1 : E r true <;> simp [h1, h, hg]

variable {O : Oracle}

/-- Determination gives equivalent questions the same answers, where the definition of each
question simulates that of an equivalent one. -/
theorem det_of_sim (hsim : ∀ q q', QE q q' → ∃ pol, Sim O pol q q') {q : Question} {β : Bool}
    (h : O.Det q β) : ∀ q', QE q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', QE q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, ih, hf, hs⟩ q' hq
  obtain ⟨pol, sim⟩ := hsim q q' hq
  refine Oracle.Det.step fun qa' hqa' => ?_
  have no_false : ∀ r r', QE r r' → qa' r' = true → ¬ E r false := fun r r' hr h1 h2 => by
    rw [hqa' _ _ (ih r false h2 r' hr)] at h1; cases h1
  cases β
  · have H := sim false (fillE E pol) qa' fun r r' hr => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (false == true) = false from rfl]
      · exact fun h1 => hqa' _ _ (ih r true (fillE_true hp h1) r' hr)
      · exact fun h1 => fillE_of_not hp (no_false r r' hr h1)
    simp only [Imp, Bool.false_eq_true, ite_false] at H
    rw [hs _ (fillE_agrees hf _)] at H
    cases h' : O.rhsWith qa' q'
    · rfl
    · cases H h'
  · have H := sim true (fillE E fun r => !pol r) qa' fun r r' hr => by
      cases hp : pol r <;> simp only [Imp, beq_self_eq_true, ite_true, Bool.false_eq_true,
        ite_false, show (true == false) = false from rfl]
      · exact fun h1 => fillE_of_not (by simp [hp]) (no_false r r' hr h1)
      · exact fun h1 => hqa' _ _ (ih r true (fillE_true (by simp [hp]) h1) r' hr)
    simp only [Imp, ite_true] at H
    exact H (hs _ (fillE_agrees hf _))

end Stainless.Equivalent
