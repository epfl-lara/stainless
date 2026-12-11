/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Eval
import Stainless.Instance.Erase
import Stainless.Respects

/-!
# The same up to type instantiation: questions

Two questions of types or truth are the same up to type instantiation (`QS`) when they ask the
same of values that are, at types or expressions that are, in environments that give such values
to the variables in scope.

Determination gives such questions the same answers (`det_of_steps`) where the definitions of
two such questions take one of three steps (`Steps`). Either each simulates the other, as for
equivalent questions (`SimS`), or the definition of one is the answer to a question that is the
same as the other: so do the questions of the type or the shape of a value at a type parameter
that only one of the environments binds. Shapes ignore the values of variables, so questions of
shapes relate types only. Such a step on the right unfolds a type parameter, to a type in a
smaller type environment (`tsize`).
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

/-- The same program, without a model of its uninterpreted functions. -/
def PE (P P' : Program) : Prop := P = P' ∧ NoModel P

/-- Questions that are the same up to type instantiation. -/
def QS : Question → Question → Prop
  | .has_type P (.Env t1 v1) v t, .has_type P' (.Env t2 v2) w u =>
    PE P P' ∧ EV v w ∧ ∃ S, TR S t1 t t2 u ∧ VRT S v1 v2
  | .holds P (.Env t1 v1) e, .holds P' (.Env t2 v2) f =>
    PE P P' ∧ ∃ S, ER S t1 e t2 f ∧ VRT S v1 v2
  | .invariant_holds P f args tenv v, .invariant_holds P' f' args' tenv' w =>
    PE P P' ∧ f = f' ∧ TRs Scope.all tenv args tenv' args' ∧ EV v w
  | .function_has_type P (.Env t1 v1) f from_ to, .function_has_type P' (.Env t2 v2) g from' to' =>
    PE P P' ∧ EV f g ∧ ∃ S, TRs S t1 from_ t2 from' ∧ TR S t1 to t2 to' ∧ VRT S v1 v2
  | .pi_has_type P (.Env t1 v1) f ps to, .pi_has_type P' (.Env t2 v2) g qs to' =>
    PE P P' ∧ EV f g ∧
      ∃ S, PRs S t1 ps t2 qs ∧ TR (S.binds (param_ids ps)) t1 to t2 to' ∧ VRT S v1 v2
  | .function_terminates P (.Env t1 v1) f from_, .function_terminates P' (.Env t2 v2) g from' =>
    PE P P' ∧ EV f g ∧ ∃ S, TRs S t1 from_ t2 from' ∧ VRT S v1 v2
  | .pi_terminates P (.Env t1 v1) f ps, .pi_terminates P' (.Env t2 v2) g qs =>
    PE P P' ∧ EV f g ∧ ∃ S, PRs S t1 ps t2 qs ∧ VRT S v1 v2
  | .sigma_has_type P (.Env t1 v1) vs ps to, .sigma_has_type P' (.Env t2 v2) ws qs to' =>
    PE P P' ∧ EVs vs ws ∧ ∃ S S', PRs S t1 ps t2 qs ∧ TR S' t1 to t2 to' ∧
      (∀ y, S' y → S.binds (param_ids ps) y) ∧ VRT S v1 v2
  | .have_types P (.Env t1 v1) vs ts, .have_types P' (.Env t2 v2) ws us =>
    PE P P' ∧ EVs vs ws ∧ ∃ S, TRs S t1 ts t2 us ∧ VRT S v1 v2
  | .params_have_types P (.Env t1 v1) vs ps, .params_have_types P' (.Env t2 v2) ws qs =>
    PE P P' ∧ EVs vs ws ∧ ∃ S, PRs S t1 ps t2 qs ∧ VRT S v1 v2
  | .all_have_type P (.Env t1 v1) vs t, .all_have_type P' (.Env t2 v2) ws u =>
    PE P P' ∧ EVs vs ws ∧ ∃ S, TR S t1 t t2 u ∧ VRT S v1 v2
  | .bag_has_type P (.Env t1 v1) xs t, .bag_has_type P' (.Env t2 v2) ys u =>
    PE P P' ∧ EB xs ys ∧ ∃ S, TR S t1 t t2 u ∧ VRT S v1 v2
  | .map_has_type P (.Env t1 v1) xs t u, .map_has_type P' (.Env t2 v2) ys t' u' =>
    PE P P' ∧ EM xs ys ∧ ∃ S, TR S t1 t t2 t' ∧ TR S t1 u t2 u' ∧ VRT S v1 v2
  | .prop_holds P (.Env t1 v1) e, .prop_holds P' (.Env t2 v2) f =>
    PE P P' ∧ ∃ S, ER S t1 e t2 f ∧ VRT S v1 v2
  | .prop_fails P (.Env t1 v1) e, .prop_fails P' (.Env t2 v2) f =>
    PE P P' ∧ ∃ S, ER S t1 e t2 f ∧ VRT S v1 v2
  | .fails P (.Env t1 v1) e, .fails P' (.Env t2 v2) f =>
    PE P P' ∧ ∃ S, ER S t1 e t2 f ∧ VRT S v1 v2
  | .ext_equal P a b, .ext_equal P' a' b' => PE P P' ∧ EV a a' ∧ EV b b'
  | .has_shape P (.Env t1 _) v t, .has_shape P' (.Env t2 _) w u =>
    PE P P' ∧ EV v w ∧ ∃ S, TR S t1 t t2 u
  | .function_has_shape P (.Env t1 _) f ts t, .function_has_shape P' (.Env t2 _) g us u =>
    PE P P' ∧ EV f g ∧ ∃ S, TRs S t1 ts t2 us ∧ TR S t1 t t2 u
  | .have_shapes P (.Env t1 _) vs ts, .have_shapes P' (.Env t2 _) ws us =>
    PE P P' ∧ EVs vs ws ∧ ∃ S, TRs S t1 ts t2 us
  | .all_have_shape P (.Env t1 _) vs t, .all_have_shape P' (.Env t2 _) ws u =>
    PE P P' ∧ EVs vs ws ∧ ∃ S, TR S t1 t t2 u
  | .bag_has_shape P (.Env t1 _) xs t, .bag_has_shape P' (.Env t2 _) ys u =>
    PE P P' ∧ EB xs ys ∧ ∃ S, TR S t1 t t2 u
  | .map_has_shape P (.Env t1 _) xs t u, .map_has_shape P' (.Env t2 _) ys t' u' =>
    PE P P' ∧ EM xs ys ∧ ∃ S, TR S t1 t t2 t' ∧ TR S t1 u t2 u'
  | _, _ => False

/-- The definition of `q` simulates that of `q'`: with answers ordered on the questions that are
the same up to type instantiation, in the direction `d` on those of polarity `pol` and in the
other on the others, the definitions are ordered in the direction `d`. -/
def SimS (O : Oracle) (pol : Question → Bool) (q q' : Question) : Prop :=
  ∀ (d : Bool) (qa qa' : Question → Bool),
    (∀ r r', QS r r' → Imp (d == pol r) (qa r) (qa' r')) →
    Imp d (O.rhsWith qa q) (O.rhsWith qa' q')

/-- The size of the type environment of a question of the type or the shape of a value. -/
noncomputable def tsize : Question → Nat
  | .has_type _ (.Env tys _) _ _ => sizeOf tys
  | .has_shape _ (.Env tys _) _ _ => sizeOf tys
  | _ => 0

/-- The steps that the definitions of two questions take. -/
def Steps (O : Oracle) (q q' : Question) : Prop :=
  (∃ pol, SimS O pol q q') ∨
  (∃ q₁, (∀ qa, O.rhsWith qa q = qa q₁) ∧ QS q₁ q') ∨
  (∃ q₁', (∀ qa, O.rhsWith qa q' = qa q₁') ∧ QS q q₁' ∧ tsize q₁' < tsize q')

variable {O : Oracle}

/-- Determination gives the questions that are the same up to type instantiation the same
answers, where their definitions take the steps. -/
theorem det_of_steps (hstep : ∀ q q', QS q q' → Steps O q q') {q : Question} {β : Bool}
    (h : O.Det q β) : ∀ q', QS q q' → O.Det q' β := by
  refine Oracle.Det.induct (fun q β => ∀ q', QS q q' → O.Det q' β) ?_ h
  rintro q β ⟨E, ih, hf, hs⟩
  suffices H : ∀ (n : Nat) q', tsize q' < n → QS q q' → O.Det q' β from
    fun q' hq => H _ q' (Nat.lt_succ_self _) hq
  intro n
  induction n with
  | zero => intro q' hn; omega
  | succ n ihn =>
    intro q' hn hq
    rcases hstep q q' hq with ⟨pol, sim⟩ | ⟨q₁, hq₁, hQ⟩ | ⟨q₁', hq₁', hQ, hlt⟩
    · refine Oracle.Det.step fun qa' hqa' => ?_
      have no_false : ∀ r r', QS r r' → qa' r' = true → ¬ E r false := fun r r' hr h1 h2 => by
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
    · have h1 := hs _ (fillE_agrees hf fun _ => true)
      have h2 := hs _ (fillE_agrees hf fun _ => false)
      rw [hq₁] at h1 h2
      have hE : E q₁ β := by
        unfold fillE at h1 h2
        by_cases ht : E q₁ true
        · simp only [ht, ite_true] at h1; exact h1 ▸ ht
        · by_cases hf' : E q₁ false
          · simp only [ht, hf', ite_true, ite_false] at h1; exact h1 ▸ hf'
          · simp only [ht, hf', ite_false] at h1 h2; rw [← h1] at h2; cases h2
      exact ih q₁ β hE q' hQ
    · have := ihn q₁' (by omega) hQ
      exact Oracle.Det.step fun qa' hqa' => by rw [hq₁']; exact hqa' _ _ this

end Stainless.Instance
