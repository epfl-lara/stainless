/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Expressions

/-!
# Subtyping

The type checker's subtyping rules, as semantic subtyping (`Subtype`, which the judgment's `sub`
rule takes under the path conditions):

- reflexivity and transitivity (`subtype_refl`, `subtype_trans`);
- tuples, componentwise (`subtype_tuple`);
- Sigma types and tuples, between each other, componentwise where each component's type is read
  in the environment that binds the earlier components (`subtype_sigma`, `subtype_tuple_sigma`,
  `subtype_sigma_tuple`, by `SigmaSub`, `TupleSigmaSub` and `SigmaTupleSub`);
- refinements: of a type into a refinement whose predicate holds of its values (a verification
  condition, `subtype_into_refinement`), of a refinement into the types of its base
  (`subtype_of_refinement`), and between refinements of one base (`subtype_refinements`).

It also gives the rule for a lambda whose parameter is of a refinement type (`Typed.lamRefined`),
from the judgment's rule for a parameter of any type (`lamGen`).
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable {O : Oracle} {P : Program}

theorem subtype_refl {env : Env} {T : Ty} : Subtype O P env T T := fun _ h => h

theorem subtype_trans {env : Env} {T U V : Ty} (h1 : Subtype O P env T U)
    (h2 : Subtype O P env U V) : Subtype O P env T V := fun v h => h2 v (h1 v h)

theorem haveTypes_sub {env : Env} : ∀ {vs : List Value} {ts us : List Ty},
    ts.length = us.length → (∀ t u, (t, u) ∈ ts.zip us → Subtype O P env t u) →
    HaveTypes O P env vs ts → HaveTypes O P env vs us
  | [], [], [], _, _, h => h
  | [], _ :: _, _, _, _, h => by
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp [Oracle.rhsWith] at this
  | _ :: _, [], _, _, _, h => by
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp [Oracle.rhsWith] at this
  | _ :: _, _ :: _, [], hl, _, _ => by simp at hl
  | v :: vs, t :: ts, u :: us, hl, hs, h => by
    obtain ⟨h1, h2⟩ := haveTypes_cons.mp h
    exact haveTypes_cons.mpr ⟨hs t u (by simp) v h1,
      haveTypes_sub (by simpa using hl) (fun t' u' hm => hs t' u' (by simp [hm])) h2⟩

/-- Tuples, componentwise. -/
theorem subtype_tuple {env : Env} {ts us : List Ty} (hl : ts.length = us.length)
    (hs : ∀ t u, (t, u) ∈ ts.zip us → Subtype O P env t u) :
    Subtype O P env (.TupleType ts) (.TupleType us) := fun v h => by
  obtain ⟨vs, rfl, hv⟩ := hasType_tuple.mp h
  exact hasType_tuple.mpr ⟨vs, rfl, haveTypes_sub hl hs hv⟩

/-- The values of the Sigma type `ps1, to1` read in `env1` have the Sigma type `ps2, to2` read
in `env2`, by the subtyping of the components' types where the earlier ones are bound. -/
inductive SigmaSub (O : Oracle) (P : Program) :
    Env → List Param → Ty → Env → List Param → Ty → Prop
  | last {env1 env2 to1 to2} : (∀ v, HasType O P env1 v to1 → HasType O P env2 v to2) →
      SigmaSub O P env1 [] to1 env2 [] to2
  | cons {env1 env2 x1 x2 t1 t2 ps1 ps2 to1 to2} :
      (∀ v, HasType O P env1 v t1 → HasType O P env2 v t2) →
      (∀ v, HasType O P env1 v t1 →
        SigmaSub O P (env_bind env1 x1 v) ps1 to1 (env_bind env2 x2 v) ps2 to2) →
      SigmaSub O P env1 (.Param x1 t1 :: ps1) to1 env2 (.Param x2 t2 :: ps2) to2

theorem SigmaSub.sound {env1 env2 : Env} {ps1 ps2 : List Param} {to1 to2 : Ty}
    (h : SigmaSub O P env1 ps1 to1 env2 ps2 to2) :
    ∀ vs, SigmaHasType O P env1 vs ps1 to1 → SigmaHasType O P env2 vs ps2 to2 := by
  induction h with
  | last h =>
    intro vs hv
    obtain ⟨v, rfl, hv'⟩ := sigmaHasType_last.mp hv
    exact sigmaHasType_last.mpr ⟨v, rfl, h v hv'⟩
  | cons h1 _ ih =>
    intro vs hv
    obtain ⟨v, rest, rfl, hv', hrest⟩ := sigmaHasType_cons.mp hv
    exact sigmaHasType_cons.mpr ⟨v, rest, rfl, h1 v hv', ih v hv' rest hrest⟩

/-- Sigma types, componentwise. -/
theorem subtype_sigma {env : Env} {ps1 ps2 : List Param} {to1 to2 : Ty}
    (h : SigmaSub O P env ps1 to1 env ps2 to2) :
    Subtype O P env (.SigmaType ps1 to1) (.SigmaType ps2 to2) := fun v hv => by
  obtain ⟨vs, rfl, hvs⟩ := hasType_sigma.mp hv
  exact hasType_sigma.mpr ⟨vs, rfl, h.sound vs hvs⟩

/-- The values of the tuple type `ts` in `env1` have the Sigma type `ps, to` in `env2`. -/
inductive TupleSigmaSub (O : Oracle) (P : Program) :
    Env → List Ty → Env → List Param → Ty → Prop
  | last {env1 env2 t to} : (∀ v, HasType O P env1 v t → HasType O P env2 v to) →
      TupleSigmaSub O P env1 [t] env2 [] to
  | cons {env1 env2 t ts x t' ps to} : (∀ v, HasType O P env1 v t → HasType O P env2 v t') →
      (∀ v, HasType O P env1 v t → TupleSigmaSub O P env1 ts (env_bind env2 x v) ps to) →
      TupleSigmaSub O P env1 (t :: ts) env2 (.Param x t' :: ps) to

theorem TupleSigmaSub.sound {env1 env2 : Env} {ts : List Ty} {ps : List Param} {to : Ty}
    (h : TupleSigmaSub O P env1 ts env2 ps to) :
    ∀ vs, HaveTypes O P env1 vs ts → SigmaHasType O P env2 vs ps to := by
  induction h with
  | last h =>
    intro vs hv
    cases vs with
    | nil =>
      have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
      simp [Oracle.rhsWith] at this
    | cons v rest =>
      obtain ⟨h1, h2⟩ := haveTypes_cons.mp hv
      cases rest with
      | nil => exact sigmaHasType_last.mpr ⟨v, rfl, h v h1⟩
      | cons _ _ =>
        have := h2.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
        simp [Oracle.rhsWith] at this
  | cons h1 _ ih =>
    intro vs hv
    cases vs with
    | nil =>
      have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
      simp [Oracle.rhsWith] at this
    | cons v rest =>
      obtain ⟨hv1, hv2⟩ := haveTypes_cons.mp hv
      exact sigmaHasType_cons.mpr ⟨v, rest, rfl, h1 v hv1, ih v hv1 rest hv2⟩

/-- A tuple type is a subtype of a Sigma type, componentwise. -/
theorem subtype_tuple_sigma {env : Env} {ts : List Ty} {ps : List Param} {to : Ty}
    (h : TupleSigmaSub O P env ts env ps to) :
    Subtype O P env (.TupleType ts) (.SigmaType ps to) := fun v hv => by
  obtain ⟨vs, rfl, hvs⟩ := hasType_tuple.mp hv
  exact hasType_sigma.mpr ⟨vs, rfl, h.sound vs hvs⟩

/-- The values of the Sigma type `ps, to` in `env1` have the tuple type `ts` in `env2`. -/
inductive SigmaTupleSub (O : Oracle) (P : Program) :
    Env → List Param → Ty → Env → List Ty → Prop
  | last {env1 env2 to t} : (∀ v, HasType O P env1 v to → HasType O P env2 v t) →
      SigmaTupleSub O P env1 [] to env2 [t]
  | cons {env1 env2 x t ps to t' ts} : (∀ v, HasType O P env1 v t → HasType O P env2 v t') →
      (∀ v, HasType O P env1 v t → SigmaTupleSub O P (env_bind env1 x v) ps to env2 ts) →
      SigmaTupleSub O P env1 (.Param x t :: ps) to env2 (t' :: ts)

theorem SigmaTupleSub.sound {env1 env2 : Env} {ps : List Param} {to : Ty} {ts : List Ty}
    (h : SigmaTupleSub O P env1 ps to env2 ts) :
    ∀ vs, SigmaHasType O P env1 vs ps to → HaveTypes O P env2 vs ts := by
  induction h with
  | last h =>
    intro vs hv
    obtain ⟨v, rfl, hv'⟩ := sigmaHasType_last.mp hv
    exact haveTypes_cons.mpr ⟨h v hv', haveTypes_nil⟩
  | cons h1 _ ih =>
    intro vs hv
    obtain ⟨v, rest, rfl, hv', hrest⟩ := sigmaHasType_cons.mp hv
    exact haveTypes_cons.mpr ⟨h1 v hv', ih v hv' rest hrest⟩

/-- A Sigma type is a subtype of a tuple type, componentwise. -/
theorem subtype_sigma_tuple {env : Env} {ps : List Param} {to : Ty} {ts : List Ty}
    (h : SigmaTupleSub O P env ps to env ts) :
    Subtype O P env (.SigmaType ps to) (.TupleType ts) := fun v hv => by
  obtain ⟨vs, rfl, hvs⟩ := hasType_sigma.mp hv
  exact hasType_tuple.mpr ⟨vs, rfl, h.sound vs hvs⟩

/-- A type is a subtype of a refinement of a supertype whose predicate holds of its values (the
type checker's verification condition, which may assume the refinements of the type). -/
theorem subtype_into_refinement {env : Env} {T A : Ty} {x : Id} {p : Expr}
    (hs : Subtype O P env T A)
    (hp : ∀ v, HasType O P env v T → Holds O P (env_bind env x v) p) :
    Subtype O P env T (.RefinementType x A p) := fun v hv =>
  hasType_refinement.mpr ⟨hs v hv, holds_iff.mpr (hp v hv)⟩

/-- A refinement is a subtype of the supertypes of its base. -/
theorem subtype_of_refinement {env : Env} {A U : Ty} {x : Id} {p : Expr}
    (hs : Subtype O P env A U) : Subtype O P env (.RefinementType x A p) U :=
  subtype_trans subtype_refinement hs

/-- Refinements of one base, where the first predicate implies the second (the type checker's
verification condition). -/
theorem subtype_refinements {env : Env} {A : Ty} {x y : Id} {p q : Expr}
    (h : ∀ v, HasType O P env v A → Holds O P (env_bind env x v) p →
      Holds O P (env_bind env y v) q) :
    Subtype O P env (.RefinementType x A p) (.RefinementType y A q) := fun v hv => by
  obtain ⟨hA, hp⟩ := hasType_refinement.mp hv
  exact hasType_refinement.mpr ⟨hA, holds_iff.mpr (h v hA (holds_iff.mp hp))⟩

theorem bind_all_of_length {xs ys : List Id} {vs : List Value} {bs : List Binding}
    (hl : xs.length = ys.length) (h : bind_all xs vs = .Ok bs) :
    ∃ bs', bind_all ys vs = .Ok bs' := by
  obtain ⟨h1, h2⟩ := bind_all_values h
  refine bind_all_exists ?_
  rw [← hl, ← h1, ← h2, List.length_map]

theorem param_ids_length : ∀ ps : List Param, (param_ids ps).length = ps.length
  | [] => by simp [param_ids]
  | .Param _ _ :: ps => by simp [param_ids, param_ids_length ps]

/-- Dependent function types, contravariantly in the parameters and covariantly in the result
(read where the parameters are bound to the arguments), where the semantics' typing of the
closures agrees on the erased parameter types. As the semantics types a closure on the values
that may have the parameter types (`PiPartial`), the contravariance is on these. -/
theorem subtype_pi (hO : O.Sound) {env : Env} {ps1 ps2 : List Param} {to1 to2 : Ty}
    (hl : ps1.length = ps2.length)
    (htag : erase_params (O.resolve_params (env_types env) ps2) =
      erase_params (O.resolve_params (env_types env) ps1))
    (hterase : erase (O.resolve (env_types env) to1) = erase (O.resolve (env_types env) to2))
    (herase : ∀ vs, MayHaveTypes O P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps2)) →
      MayHaveTypes O P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps1)))
    (hto' : Subtype O P (.Env [] (env_vars env)) (erase (O.resolve (env_types env) to1))
      (erase (O.resolve (env_types env) to2)))
    (hshape : ∀ vs,
      MayHaveShapes O P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps2)) →
      MayHaveShapes O P (.Env [] (env_vars env)) vs (erase_params (O.resolve_params (env_types env) ps1)))
    (htoS : ∀ r, HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to1)) →
      HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to2)))
    (hps : ∀ vs, ParamsMayHaveTypes O P env vs ps2 → ParamsMayHaveTypes O P env vs ps1)
    (hto : ∀ vs bs1 bs2 r, ParamsMayHaveTypes O P env vs ps2 →
      bind_all (param_ids ps1) vs = .Ok bs1 → bind_all (param_ids ps2) vs = .Ok bs2 →
      HasType O P (.Env (env_types env) (append_env bs1 (env_vars env))) r to1 →
      HasType O P (.Env (env_types env) (append_env bs2 (env_vars env))) r to2) :
    Subtype O P env (.PiType ps1 to1) (.PiType ps2 to2) := fun f hf => by
  obtain ⟨params, body, cenv, rfl, hadm, he, hpart, hterm⟩ := hasType_pi.mp hf
  have hl' : (param_ids ps2).length = (param_ids ps1).length := by
    rw [param_ids_length, param_ids_length, hl]
  have hT : erase (O.resolve (env_types env) (.PiType ps1 to1)) =
      erase (O.resolve (env_types env) (.PiType ps2 to2)) := by
    rw [resolve_pi hO, resolve_pi hO]; simp only [Stainless.Semantics.erase, htag, hterase]
  refine hasType_pi.mpr ⟨params, body, cenv, rfl, by rwa [← Stainless.Equivalent.admitted_erase hT],
    he.trans htag.symm, ?_, ?_⟩
  · intro vs fuel r bs2 hbs2 hr
    obtain ⟨bs1, hbs1⟩ := bind_all_of_length hl' hbs2
    obtain ⟨h0, h1, h2⟩ := hpart vs fuel r bs1 hbs1 hr
    exact ⟨fun hm => htoS r (h0 (hshape vs hm)), fun hm => hto' r (h1 (herase vs hm)),
      fun hm => hto vs bs1 bs2 r hm hbs1 hbs2 (h2 (hps vs hm))⟩
  · exact fun hT vs hm => hterm hT vs (hps vs hm)

/-- Whenever the closure `f` returns on values that may have the parameter types, it returns a
value of the result type, both at the erased types and at the given ones. -/
def FunPartial (O : Oracle) (P : Program) (env : Env) (f : Value) (from_ : List Ty) (to : Ty) :
    Prop :=
  ∀ vs fuel r, apply O.highA P true fuel f vs = .Ok r →
    (MayHaveShapes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_)) →
      HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to))) ∧
    (MayHaveTypes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from_)) →
      HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to))) ∧
    (MayHaveTypes O P env vs from_ → HasType O P env r to)

/-- The closure `f` returns on all values that may have the parameter types. -/
def FunTerminates (O : Oracle) (P : Program) (env : Env) (f : Value) (from_ : List Ty) : Prop :=
  ∀ vs, MayHaveTypes O P env vs from_ → ∃ fuel r, apply O.lowA P true fuel f vs = .Ok r

theorem funPartial_iff {env : Env} {f : Value} {from_ : List Ty} {to : Ty} :
    O.DetA (.function_has_type P env f from_ to) true ↔ FunPartial O P env f from_ to := by
  constructor
  · intro h vs fuel r hr
    have := h.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upperH O)) respecting_upperH
    simp only [Oracle.rhsWith, decide_eq_true_eq] at this
    have := this vs fuel r
    rw [apply_highA] at hr
    have hr' : apply_with O (O.fillA listTypingH) P true fuel f vs = .Ok r := by
      rw [show O.fillA listTypingH = upperH O from rfl,
        apply_with_congr' (fun _ => (agree_upperH_high : AgreeGuard (upperH O) _))]; exact hr
    simp only [hr', decide_true, Bool.not_true, Bool.false_or, Bool.and_eq_true,
      Bool.or_eq_true, Bool.not_eq_true'] at this
    refine ⟨fun hm => ?_, fun hm => ?_, fun hm => ?_⟩
    · rcases this.1 with h1 | h1
      · exact absurd (upperH_have_shapes.mpr hm) (upperH_ne h1)
      · exact upperH_has_shape.mp h1
    · rcases this.2.1 with h1 | h1
      · exact absurd (upperH_have_types.mpr hm) (upperH_ne h1)
      · exact upperH_has_type.mp h1
    · rcases this.2.2 with h1 | h1
      · exact absurd (upperH_have_types.mpr hm) (upperH_ne h1)
      · exact upperH_has_type.mp h1
  · intro h
    refine Oracle.DetA.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, decide_eq_true_eq]
    intro vs fuel r
    by_cases h2 : apply_with O qa P true fuel f vs = .Ok r <;> simp [h2]
    have h2' : apply O.highA P true fuel f vs = .Ok r := by
      rw [apply_highA]; exact apply_with_ok_mono (Oracle.ConsistentA.below_high hqa) h2
    obtain ⟨hs, ha, hb⟩ := h vs fuel r h2'
    refine ⟨?_, ?_, ?_⟩
    · by_cases hd : O.DetA (.have_shapes P (.Env [] (env_vars env)) vs
          (erase_all (O.resolve_all (env_types env) from_))) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (hs hd))
    · by_cases hd : O.DetA (.have_types P (.Env [] (env_vars env)) vs
          (erase_all (O.resolve_all (env_types env) from_))) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (ha hd))
    · by_cases hd : O.DetA (.have_types P env vs from_) false
      · exact Or.inl (hqa _ _ hd)
      · exact Or.inr (hqa _ _ (hb hd))

theorem funTerminates_iff {env : Env} {f : Value} {from_ : List Ty} :
    O.DetA (.function_terminates P env f from_) true ↔
      (Total P → FunTerminates O P env f from_) := by
  cases P with
  | Program fs cs ss is eq ft =>
    cases ft
    · simp only [Total]
      constructor
      · intro _ h; cases h
      · intro _; exact Oracle.DetA.leaf fun _ _ => rfl
    · simp only [Total, forall_const]
      constructor
      · intro h vs hm
        have := h.rhs (Oracle.consistent_fillA _ : O.ConsistentA (upper O)) respecting_upper
        simp only [Oracle.rhsWith, decide_eq_true_eq] at this
        have := this vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at this
        rcases this with h1 | h1
        · exact absurd (upper_have_types.mpr hm) (upper_ne h1)
        · obtain ⟨fuel, r, hr⟩ := h1
          refine ⟨fuel, r, ?_⟩
          rw [apply_lowA, ← apply_with_congr' (fun _ => (agree_upper_low : AgreeGuard (upper O) _))]
          exact hr
      · intro h
        refine Oracle.DetA.step fun qa hqa => ?_
        simp only [Oracle.rhsWith, decide_eq_true_eq]
        intro vs
        simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq]
        by_cases hd : O.DetA
            (.have_types (.Program fs cs ss is eq .TotalFunctions) env vs from_) false
        · exact Or.inl (hqa _ _ hd)
        · obtain ⟨fuel, r, hr⟩ := h vs hd
          rw [apply_lowA] at hr
          exact Or.inr ⟨fuel, r, apply_with_ok_mono (Oracle.ConsistentA.above_fill hqa) hr⟩

/-- The values of a type of functions. -/
theorem hasType_function {env : Env} {f : Value} {from_ : List Ty} {to : Ty} :
    HasType O P env f (.FunctionType from_ to) ↔
      ∃ params body cenv, f = .ClosureV params body cenv ∧
        admitted O P (O.resolve (env_types env) (.FunctionType from_ to)) f = true ∧
        erase_all (O.resolve_all (env_types cenv) (param_types params)) =
          erase_all (O.resolve_all (env_types env) from_) ∧
        FunPartial O P env f from_ to ∧ (Total P → FunTerminates O P env f from_) := by
  rw [← funPartial_iff, ← funTerminates_iff]
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases f <;> try cases this
    simp only [Bool.and_eq_true, decide_eq_true_eq, Oracle.fillA_true] at this
    exact ⟨_, _, _, rfl, this.2.2, this.1.1, this.1.2, this.2.1⟩
  · rintro ⟨params, body, cenv, rfl, ha, he, h1, h2⟩
    refine Oracle.DetA.step fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ h1, hqa _ _ h2]; simp [he, ha]

/-- Types of functions, contravariantly in the parameters and covariantly in the result, where
the semantics' typing of the closures agrees on the erased parameter types. -/
theorem subtype_function (hO : O.Sound) {env : Env} {from1 from2 : List Ty} {to1 to2 : Ty}
    (htag : erase_all (O.resolve_all (env_types env) from2) =
      erase_all (O.resolve_all (env_types env) from1))
    (hterase : erase (O.resolve (env_types env) to1) = erase (O.resolve (env_types env) to2))
    (herase : ∀ vs, MayHaveTypes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from2)) →
      MayHaveTypes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from1)))
    (hto' : Subtype O P (.Env [] (env_vars env)) (erase (O.resolve (env_types env) to1))
      (erase (O.resolve (env_types env) to2)))
    (hshape : ∀ vs,
      MayHaveShapes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from2)) →
      MayHaveShapes O P (.Env [] (env_vars env)) vs (erase_all (O.resolve_all (env_types env) from1)))
    (htoS : ∀ r, HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to1)) →
      HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) to2)))
    (hfrom : ∀ vs, MayHaveTypes O P env vs from2 → MayHaveTypes O P env vs from1)
    (hto : Subtype O P env to1 to2) :
    Subtype O P env (.FunctionType from1 to1) (.FunctionType from2 to2) := fun f hf => by
  obtain ⟨params, body, cenv, rfl, ha, he, hpart, hterm⟩ := hasType_function.mp hf
  have hT : erase (O.resolve (env_types env) (.FunctionType from1 to1)) =
      erase (O.resolve (env_types env) (.FunctionType from2 to2)) := by
    rw [resolve_function hO, resolve_function hO]; simp only [Stainless.Semantics.erase, htag, hterase]
  refine hasType_function.mpr ⟨params, body, cenv, rfl,
    by rwa [← Stainless.Equivalent.admitted_erase hT], he.trans htag.symm, ?_, ?_⟩
  · intro vs fuel r hr
    obtain ⟨h0, h1, h2⟩ := hpart vs fuel r hr
    exact ⟨fun hm => htoS r (h0 (hshape vs hm)), fun hm => hto' r (h1 (herase vs hm)),
      fun hm => hto r (h2 (hfrom vs hm))⟩
  · exact fun hT vs hm => hterm hT vs (hfrom vs hm)

/-- Values of decided types that are subtypes: those that may have the subtype may have the
supertype, which is what the contravariance of the parameters asks. -/
theorem mayHaveTypes_sub {env : Env} {ts us : List Ty} {vs : List Value}
    (hw : O.WF (.have_types P env vs ts)) (hl : ts.length = us.length)
    (hs : ∀ t u, (t, u) ∈ ts.zip us → Subtype O P env t u)
    (h : MayHaveTypes O P env vs ts) : MayHaveTypes O P env vs us :=
  (haveTypes_sub hl hs (h.of_wf hw)).may

end

section
variable {O : Oracle} {P : Program}

/-- A predicate that evaluates to `false` is determined not to hold. -/
theorem holds_false (hO : O.Sound) {env : Env} {p : Expr}
    (h : Evals O P env p (.BoolV false)) : O.DetA (.holds P env p) false := by
  refine Oracle.DetA.step fun qa hqa => ?_
  simp only [Oracle.rhsWith, decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
  intro fuel v
  by_cases hv : eval_with O qa P true fuel env p = .Ok v
  · rw [EvalsH.eq_of_evals hO ⟨fuel, hqa.eval_high hv⟩ h]; simp [value_holds_with]
  · simp [hv]

/-- A value that isn't determined not to have the type of a parameter of a refinement of a type
of `Ground`, whose predicate evaluates to a Boolean on it, has the type. -/
theorem paramsMayHaveTypes_refinement (hO : O.Sound) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {A : Ty} (hA : Ground A) {env : Env}
    {x y : Id} {p : Expr} {v : Value}
    (hp : HasType O P env v A → ∃ b, Evals O P (env_bind env y v) p (.BoolV b))
    (h : ParamsMayHaveTypes O P env [v] [.Param x (.RefinementType y A p)]) :
    HasType O P env v (.RefinementType y A p) := by
  obtain ⟨β, hβ⟩ := hA.wf hO hAd env v
  have hpar : ∀ {γ : Bool}, O.DetA (.has_type P env v (.RefinementType y A p)) γ →
      O.DetA (.params_have_types P env [v] [.Param x (.RefinementType y A p)]) γ := by
    intro γ hγ
    refine Oracle.DetA.step fun qa hqa => ?_
    have h2 : O.DetA (.params_have_types P (env_bind env x v) [] []) true :=
      Oracle.DetA.leaf fun _ _ => rfl
    simp only [Oracle.rhsWith]
    rw [hqa _ _ hγ, hqa _ _ h2, Bool.and_true]
  cases β
  · refine absurd (hpar (Oracle.DetA.step fun qa hqa => ?_)) h
    simp only [Oracle.rhsWith]
    rw [hqa _ _ hβ.detA]; rfl
  · obtain ⟨b, hb⟩ := hp hβ.detA
    cases b
    · refine absurd (hpar (Oracle.DetA.step fun qa hqa => ?_)) h
      simp only [Oracle.rhsWith]
      rw [hqa _ _ (holds_false hO hb), Bool.and_false]
    · exact hasType_refinement.mpr ⟨hβ.detA, holds_iff.mpr ⟨_, hb, rfl⟩⟩

end

/-- Pi introduction for a parameter of a refinement `{y: A | p}` of a type of `Ground`, where the
predicate is a Boolean on the values of `A` (as the checker types it): the body is typed where the
parameter has the refinement type. The results on the values of `A` that the predicate rejects
are values of the erased result type, which the semantics of Pi types asks of a closure. -/
theorem Typed.lamRefined (hO : O.Sound) (hV : Stainless.Equivalent.RespectsValues O) {WT : Program → Value → Prop}
    (hAd : O.Admissible WT P) {S : Sig} {C : Env → Id → List Value → Prop}
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {x y : Id} {A B : Ty} {p body : Expr}
    (hA : Ground A) (hxp : NotFree x (.RefinementType y A p))
    (hp : ∀ env, Sat O P Γ env → Φ env → ∀ v, HasType O P env v A →
      ∃ b, Evals O P (env_bind env y v) p (.BoolV b))
    (herased : ∀ env, Sat O P Γ env → Φ env → ∀ v r, HasType O P env v A →
      EvalsH O P (env_bind env x v) body r → HasType O P env r (erase B))
    (hE : Erasable B) (hsA : ShapeTyped O P A) (hsB : TypedShape O P (erase B))
    (hb : Typed O P S C (BindLam Φ x) ((x, .RefinementType y A p) :: Γ) body B)
    (hadm : LamAdmissible O P [.Param x (.RefinementType y A p)] body
      (.PiType [.Param x (.RefinementType y A p)] B)) :
    Typed O P S C Φ Γ (.Lambda [.Param x (.RefinementType y A p)] body)
      (.PiType [.Param x (.RefinementType y A p)] B) := by
  have he : ∀ tenv, erase (O.resolve tenv (.RefinementType y A p)) = A := fun tenv => by
    rw [(Erasable.refine (x := y) (p := p) (.same hA)).resolve hO]
    simp [Stainless.Semantics.erase, hA.erase]
  refine .lamGen hxp (fun env hs hφ v hv => ?_) (fun env hs hφ v r hv hr => ?_)
    (fun env hs hφ v r hv hr => ?_) hb hadm
  · exact paramsMayHaveTypes_refinement hO hAd hA (hp env hs hφ v) hv
  · rw [he] at hv
    rw [hE.resolve hO]
    obtain ⟨w, hw, hwA⟩ := mayHaveTypes_ground hO hA hAd (hA.mayHaveTypes_env hO hV hv (env' := env))
    simp only [List.cons.injEq, and_true] at hw
    subst hw
    exact hE.ground.hasType_env hO hV (herased env hs hφ _ r hwA hr)
  · rw [he] at hv
    rw [hE.resolve hO]
    obtain ⟨w, hw, hwA⟩ := mayHaveShapes_ground hO hA hAd (hA.mayHaveShapes_env hO hV hv (env' := env))
    simp only [List.cons.injEq, and_true] at hw
    subst hw
    exact hE.ground.hasShape_env hO hV (hsB env r (herased env hs hφ _ r (hsA env _ hwA) hr))

section
variable {O : Oracle} {P : Program}

/-- The values of a type of `Ground` have its shape: a function of the type returns values of the
shape of its result type on arguments of the shape of its parameter type. -/
theorem Ground.typedShape (hO : O.Sound) (hV : Stainless.Equivalent.RespectsValues O) {A : Ty} (h : Ground A) :
    TypedShape O P A := by
  cases h with
  | prim h => exact h.typedShape
  | @fn A B hA hB =>
    intro env f hf
    obtain ⟨params, body, cenv, rfl, ha, he, hpart, -⟩ := hasType_function.mp hf
    have hfs : O.DetA (.function_has_shape P env (.ClosureV params body cenv) [A] B) true := by
      refine Oracle.DetA.step fun qa hqa => ?_
      simp only [Oracle.rhsWith, decide_eq_true_eq]
      intro vs fuel r
      by_cases hr : apply_with O qa P true fuel (.ClosureV params body cenv) vs = .Ok r <;>
        simp [hr]
      have hr : apply O.highA P true fuel (.ClosureV params body cenv) vs = .Ok r := by
        rw [apply_highA]; exact apply_with_ok_mono (Oracle.ConsistentA.below_high hqa) hr
      by_cases hd : O.DetA (.have_shapes P env vs [A]) false
      · simp [hqa _ _ hd]
      · have := (hpart vs fuel r hr).1 (by
          rw [resolve_cons hO, resolve_nil hO, hA.resolve hO]
          simp only [erase_all, hA.erase]; exact hA.mayHaveShapes_env hO hV hd)
        rw [hB.resolve hO, hB.erase] at this
        simp [hqa _ _ (hB.hasShape_env hO hV this (env' := env))]
    refine Oracle.DetA.step fun qa hqa => ?_
    simp only [Oracle.rhsWith, ha, he, decide_true, Bool.true_and, hqa _ _ hfs]

/-- A curried function is typed: the first projection of two integers. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x y : Id} (hO : O.Sound)
    (hxy : x ≠ y)
    (hV : Stainless.Equivalent.RespectsValues O)
    (h1 : LamAdmissible O P [.Param x .IntegerType] (.Lambda [.Param y .IntegerType] (.Variable x))
      (.PiType [.Param x .IntegerType] (.PiType [.Param y .IntegerType] .IntegerType)))
    (h2 : LamAdmissible O P [.Param y .IntegerType] (.Variable x)
      (.PiType [.Param y .IntegerType] .IntegerType)) :
    Typed O P S C Φ []
      (.Lambda [.Param x .IntegerType] (.Lambda [.Param y .IntegerType] (.Variable x)))
      (.PiType [.Param x .IntegerType] (.PiType [.Param y .IntegerType] .IntegerType)) :=
  .lam (.prim .int) (.pi (.prim .int) (.same (.prim .int))) Prim.int.shapeTyped
    ((Ground.fn (.prim .int) (.prim .int)).typedShape hO hV)
    (.lam (.prim .int) (.same (.prim .int)) Prim.int.shapeTyped Prim.int.typedShape
      (.var (.tail hxy ((Ground.prim .int).notFree y) .head)) h2) h1

end

end Stainless.Typing
