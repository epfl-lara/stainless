/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Judgment

/-!
# Calls to the program's functions in the judgment

The judgment's call rule relates the arguments' types and the call's type to the signature's
types in the environment of the body, semantically. This file gives the forms of it that the
types decide:

- `Typed.callPrim`: a function of primitive types, whose values don't depend on the
  environment.
- `Typed.callInst`: a polymorphic function, whose types match the call's with the type
  parameters bound to the type arguments (`pair_type`), as SystemFR's application of a type
  abstraction.
- `Typed.callRename`: a monomorphic function whose result type refers to its parameters (a
  postcondition), called on variables. The call has the result type with the parameters read as
  the arguments (`RenamesAll`), as SystemFR's substitution in the result type of a dependent
  function type. The type environment of a monomorphic function's body is empty, so the rule
  takes the caller's to be empty too, as it is in the body of a monomorphic function.

`sigSound_extend` proves a table extended with a function sound when the judgment types the
function's body under the table, from the environment that binds its parameters (`Root`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

section
variable {O : Oracle} {P : Program}

theorem ArgsHaveTypes.prim {env env' : Env} : ∀ {vs : List Value} {As : List Ty},
    (∀ A ∈ As, Prim A) → ArgsHaveTypes O P env vs As → ArgsHaveTypes O P env' vs As
  | _, _, _, .nil => .nil
  | _, _, hp, .cons hv hvs =>
    .cons ((hp _ List.mem_cons_self).hasType_env hv)
      (ArgsHaveTypes.prim (fun A hA => hp A (List.mem_cons_of_mem _ hA)) hvs)

/-- The types `As'` match `As` with the type parameters bound to the type arguments, pairing no
variables. -/
inductive ArgsInst (tparams : List Id) (tps : List Ty) : List Ty → List Ty → Prop
  | nil : ArgsInst tparams tps [] []
  | cons {A' A As' As} : (∀ tenv, pair_type tenv (bind_types tparams tps tenv) [] A' A = some []) →
      ArgsInst tparams tps As' As → ArgsInst tparams tps (A' :: As') (A :: As)

theorem ArgsInst.hasTypes (hO : O.Sound) (hV : RespectsValues O) {tparams : List Id} {tps : List Ty} {tys : List TypeBinding}
    {vars : List Binding} : ∀ {As' As : List Ty} {vs : List Value}, ArgsInst tparams tps As' As →
      ArgsHaveTypes O P (.Env tys vars) vs As' →
      ArgsHaveTypes O P (.Env (bind_types tparams tps tys) []) vs As
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hA hAs, .cons hv hvs =>
    .cons (hasType_of_caller hO hV (hA tys) hv) (ArgsInst.hasTypes hO hV hAs hvs)

/-- Typed arguments, from a typed argument. -/
theorem Typed.single {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {a : Expr} {A : Ty} (h : Typed O P S C Φ Γ a A) :
    ∀ a' A', (a', A') ∈ [a].zip [A] → Typed O P S C Φ Γ a' A' := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq]
  rintro _ _ ⟨rfl, rfl⟩
  exact h

/-- A call to a function of primitive types has the signature's types. -/
theorem Typed.callPrim {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {f : Id} {s : Signature} {tps : List Ty} {args : List Expr}
    (hf : S f = some s) (hAs : ∀ A ∈ s.types, Prim A) (hB : Prim s.result)
    (hl : args.length = s.types.length)
    (ha : ∀ a A, (a, A) ∈ args.zip s.types → Typed O P S C Φ Γ a A)
    (hpre : ∀ env, s.pre env)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps args) s.result :=
  .call hf hl ha (fun _ _ _ _ hv => hv.prim hAs) (fun _ _ _ _ _ _ _ _ hr => hB.hasType_env hr)
    (fun _ _ _ _ _ _ _ => hpre _) hc

theorem ArgsHaveTypes.closed {env env' : Env} : ∀ {vs : List Value} {As : List Ty},
    (∀ A ∈ As, Closed O P A) → ArgsHaveTypes O P env vs As → ArgsHaveTypes O P env' vs As
  | _, _, _, .nil => .nil
  | _, _, hp, .cons hv hvs =>
    .cons (hp _ List.mem_cons_self _ _ _ hv)
      (ArgsHaveTypes.closed (fun A hA => hp A (List.mem_cons_of_mem _ hA)) hvs)

/-- A call to a function of closed types (such as primitive types and monomorphic sorts without
invariants) has the signature's types. -/
theorem Typed.callClosed {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {f : Id} {s : Signature} {tps : List Ty} {args : List Expr}
    (hf : S f = some s) (hAs : ∀ A ∈ s.types, Closed O P A) (hB : Closed O P s.result)
    (hl : args.length = s.types.length)
    (ha : ∀ a A, (a, A) ∈ args.zip s.types → Typed O P S C Φ Γ a A)
    (hpre : ∀ env, s.pre env)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps args) s.result :=
  .call hf hl ha (fun _ _ _ _ hv => hv.closed hAs) (fun _ _ _ _ _ _ _ _ hr => hB _ _ _ hr)
    (fun _ _ _ _ _ _ _ => hpre _) hc

/-- A call to a polymorphic function has the signature's types with the type arguments for the
type parameters: the arguments' types `As'` are the parameter types, and the result type is
`B'`, up to that instantiation (`pair_type`). The result type doesn't refer to the
parameters. -/
theorem Typed.callInst (hO : O.Sound) (hV : RespectsValues O) {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {f : Id} {s : Signature} {tps : List Ty} {args : List Expr}
    {As' : List Ty} {B' : Ty} (hf : S f = some s) (hAs : ArgsInst s.tparams tps As' s.types)
    (hx : ∀ x ∈ s.params, NotFree x s.result)
    (hB : ∀ tenv, pair_type (bind_types s.tparams tps tenv) tenv [] s.result B' = some [])
    (hl : args.length = As'.length) (ha : ∀ a A, (a, A) ∈ args.zip As' → Typed O P S C Φ Γ a A)
    (hpre : ∀ env, s.pre env)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps args) B' := by
  refine .call hf hl ha (fun env _ _ vs hv => ?_) (fun env _ _ vs bs r _ hbs hr => ?_)
    (fun _ _ _ _ _ _ _ => hpre _) hc
  · obtain ⟨tys, vars⟩ := env
    exact hAs.hasTypes hO hV hv
  · obtain ⟨tys, vars⟩ := env
    have hr' := (hasType_binds hO hV fun y w hm => hx y (bind_all_mem hbs y w hm)).mp hr
    exact hasType_pair_closed hO hV (hB tys) hr'

/-- `B'` is `B` with the parameters `xs` read as the variables `zs`, and refers to no other
variable. -/
def RenamesAll (xs zs : List Id) (B B' : Ty) : Prop :=
  ∃ ps, pair_type [] [] [] B B' = some ps ∧
    ∀ a b, IdPair.IdPair a b ∈ ps → ∃ i : Nat, xs[i]? = some a ∧ zs[i]? = some b

theorem lookup_bind_all : ∀ {xs : List Id} {vs : List Value} {bs : List Binding},
    bind_all xs vs = .Ok bs → xs.Nodup → ∀ {i : Nat} {a : Id} {v : Value}, xs[i]? = some a →
      vs[i]? = some v → lookup_var bs a = .Ok v
  | [], _, _, _, _, _, _, _, hi, _ => by simp at hi
  | x :: xs, _, _, h, hnd, i, a, v, hi, hv => by
    obtain ⟨w, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi hv
      subst hi hv
      simp [lookup_var]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi hv
      have hne : a ≠ x := fun he => (List.nodup_cons.mp hnd).1 (he ▸ List.mem_of_getElem? hi)
      simp only [lookup_var, hne, dite_false]
      exact lookup_bind_all hbs (List.nodup_cons.mp hnd).2 hi hv

theorem evalsList_cons_inv {env : Env} {e : Expr} {es : List Expr} {vs : List Value}
    (h : EvalsList O P env (e :: es) vs) :
    ∃ v vs', vs = v :: vs' ∧ Evals O P env e v ∧ EvalsList O P env es vs' := by
  obtain ⟨n, hn⟩ := h
  rw [eval_list] at hn
  split at hn
  · next v he =>
    split at hn
    · next vs' hes =>
      simp only [Result.Ok.injEq] at hn
      exact ⟨v, vs', hn.symm, ⟨n, he⟩, ⟨n, hes⟩⟩
    all_goals cases hn
  all_goals cases hn

theorem evalsList_vars {tys : List TypeBinding} {vars : List Binding} :
    ∀ {zs : List Id} {vs : List Value}, EvalsList O P (.Env tys vars) (zs.map .Variable) vs →
      ∀ {i : Nat} {z : Id}, zs[i]? = some z → ∃ v, vs[i]? = some v ∧ lookup_var vars z = .Ok v
  | [], _, _, _, _, hi => by simp at hi
  | z' :: zs, _, h, i, z, hi => by
    obtain ⟨v, vs', rfl, hv, hvs⟩ := evalsList_cons_inv h
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hi
      subst hi
      exact ⟨v, rfl, lookup_of_evals_var hv⟩
    | succ k =>
      simp only [List.getElem?_cons_succ] at hi ⊢
      exact evalsList_vars hvs hi

/-- A call to a monomorphic function on variables has the result type with the parameters read
as the arguments: SystemFR's rule for dependent function types, for a result type that refers to
the parameters (a postcondition). -/
theorem Typed.callRename (hO : O.Sound) (hV : RespectsValues O) {S : Sig}
    {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)} {f : Id}
    {s : Signature} {tps : List Ty} {zs : List Id} {As' : List Ty} {B' : Ty}
    (hf : S f = some s) (htp : s.tparams = []) (hnd : s.params.Nodup)
    (hr : RenamesAll s.params zs s.result B')
    (htys : ∀ env, Sat O P Γ env → Φ env → env_types env = [])
    (hA : ∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
      ArgsHaveTypes O P (.Env [] []) vs s.types)
    (hl : zs.length = As'.length)
    (ha : ∀ a A, (a, A) ∈ (zs.map .Variable).zip As' → Typed O P S C Φ Γ a A)
    (hpre : ∀ env, s.pre env)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env (zs.map .Variable) vs →
      C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps (zs.map .Variable)) B' := by
  refine .call hf (by simpa using hl) ha (fun env hs hφ vs hv => ?_)
    (fun env hs hφ vs bs r hvs hbs hr' => ?_) (fun _ _ _ _ _ _ _ => hpre _) hc
  · rw [htp, htys env hs hφ]
    simpa [bind_types] using hA env hs hφ vs hv
  · obtain ⟨tys, vars⟩ := env
    have htys' : tys = [] := htys _ hs hφ
    subst htys'
    rw [htp] at hr'
    simp only [env_types, bind_types] at hr'
    obtain ⟨ps, hps, hp⟩ := hr
    refine hasType_match hO hV ⟨[], ps, hps, Rel.of_captures ((captures_iff _ _ _).2
      fun a b hm => ?_)⟩ hr'
    obtain ⟨i, hi, hz⟩ := hp a b hm
    obtain ⟨v, hvi, hl⟩ := evalsList_vars hvs hz
    rw [lookup_eq, lookup_bind_all hbs hnd hi hvi, hl]
    simp [lk, eqv_refl]

/-- The environment of a function's body: its type parameters bound to type arguments, and its
parameters bound to values. -/
def Root (tparams params : List Id) (env : Env) : Prop :=
  ∃ tps tenv vs bs, bind_all params vs = .Ok bs ∧ env = .Env (bind_types tparams tps tenv) bs

/-- The environment of a monomorphic function's body binds no type. -/
theorem Root.types {params : List Id} {env : Env} (h : Root [] params env) :
    env_types env = [] := by
  obtain ⟨_, _, _, _, _, rfl⟩ := h
  simp [env_types, bind_types]

/-- A function whose body the judgment types, under the signatures of the functions defined
before it, is total at its signature: the table extended with it is sound. Functions that don't
call each other recursively get their signatures this way, in the order of their definitions. -/
theorem sigSound_extend (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {S : Sig}
    (hS : SigSound O P S) {f : Id} {s : Signature} {body : Expr}
    (hdef : Defines P f s.tparams s.params body) (hl : s.params.length = s.types.length)
    (hxA : ∀ x ∈ s.params, ∀ A ∈ s.types, NotFree x A) {C : Env → Id → List Value → Prop}
    (hb : Typed O P S C (fun env => Root s.tparams s.params env ∧ s.pre env)
      (s.params.zip s.types) body s.result) :
    SigSound O P (S.extend f s) := by
  intro g s' hg
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq] at hg
    subst hg
    refine ⟨hl, fun tps tenv vs hv hp => ?_⟩
    obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans hv.length_eq.symm)
    exact call_of_reduces hO hdef hbs tps tenv
      (hb.sound hO hV hT hAd hS _ (sat_of_bind_all hO hV hbs hxA hv)
        ⟨⟨tps, tenv, vs, bs, hbs, rfl⟩, hp bs hbs⟩)
  · simp only [Sig.extend, hgf, ↓reduceIte] at hg
    exact hS g s' hg

/-- The identity on integers, defined as a function of the program, is total, and a call to it
is typed. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {f x : Id}
    (hdef : Defines P f [] [x] (.Variable x)) :
    SigSound O P (Sig.empty.extend f (.plain [] [x] [.IntegerType] .IntegerType)) ∧
      Typed O P (Sig.empty.extend f (.plain [] [x] [.IntegerType] .IntegerType)) (fun _ _ _ => True)
        (fun _ => True) [] (.FunctionInvocation f [] [.IntegerLiteral 3]) .IntegerType :=
  ⟨sigSound_extend hO hV hT hAd sigSound_empty hdef rfl (by simp [(Ground.prim .int).notFree x])
      (C := fun _ _ _ => True) (.var .head),
    .callPrim (s := (.plain [] [x] [.IntegerType] .IntegerType)) (by simp [Sig.extend])
      (by simp; exact .int) .int rfl (Typed.single .int) (fun _ => trivial)
      fun _ _ _ _ _ => trivial⟩

/-- A function of two parameters, `snd(x: Int, y: Boolean): Boolean = y`, is total, and a call to
it is typed. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {f x y : Id} (hyx : y ≠ x)
    (hdef : Defines P f [] [x, y] (.Variable y)) :
    SigSound O P (Sig.empty.extend f (.plain [] [x, y] [.IntegerType, .BooleanType] .BooleanType)) ∧
      Typed O P (Sig.empty.extend f (.plain [] [x, y] [.IntegerType, .BooleanType] .BooleanType))
        (fun _ _ _ => True) (fun _ => True) []
        (.FunctionInvocation f [] [.IntegerLiteral 1, .BooleanLiteral true]) .BooleanType := by
  refine ⟨sigSound_extend hO hV hT hAd sigSound_empty hdef rfl ?_ (C := fun _ _ _ => True)
      (.var (.tail hyx ((Ground.prim .bool).notFree x) .head)), ?_⟩
  · simp [(Ground.prim .int).notFree, (Ground.prim .bool).notFree]
  · refine .callPrim (s := (.plain [] [x, y] [.IntegerType, .BooleanType] .BooleanType))
      (by simp [Sig.extend]) ?_ .bool rfl ?_ (fun _ => trivial) fun _ _ _ _ _ => trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro A (rfl | rfl)
      · exact .int
      · exact .bool
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
        or_false, Prod.mk.injEq]
      rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .int
      · exact .bool

theorem notFree_typeParameter (x T : Id) : NotFree x (.TypeParameter T) := by
  simpa [erase] using notFree_erase x (.TypeParameter T)

/-- The polymorphic identity `id[T](x: T): T = x` is total, and its call on an integer, with the
type argument `Int`, is typed at `Int`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    {f x T : Id}
    (hdef : Defines P f [T] [x] (.Variable x)) :
    SigSound O P (Sig.empty.extend f (.plain [T] [x] [.TypeParameter T] (.TypeParameter T))) ∧
      Typed O P (Sig.empty.extend f (.plain [T] [x] [.TypeParameter T] (.TypeParameter T)))
        (fun _ _ _ => True) (fun _ => True) []
        (.FunctionInvocation f [.IntegerType] [.IntegerLiteral 3]) .IntegerType := by
  refine ⟨sigSound_extend hO hV hT hAd sigSound_empty hdef rfl
      (by simp [notFree_typeParameter]) (C := fun _ _ _ => True) (.var .head),
    .callInst hO hV (s := (.plain [T] [x] [.TypeParameter T] (.TypeParameter T)))
      (by simp [Sig.extend]) (.cons (fun tenv => ?_) .nil) (by simp [notFree_typeParameter])
      (fun tenv => ?_) rfl (Typed.single .int) (fun _ => trivial)
      fun _ _ _ _ _ => trivial⟩
  · exact pair_to_arg (a := T) (by simp [bind_types, lookup_type]) (Ground.prim .int).closed
      (by simp)
  · exact pair_of_arg (a := T) (by simp [bind_types, lookup_type]) (Ground.prim .int).closed
      (by simp)

/-- The type of the Booleans that are `true`, `{b: Boolean | b}`. -/
abbrev TrueType : Ty := .RefinementType "b" .BooleanType (.Variable "b")

theorem hasType_trueType (hO : O.Sound) (hV : RespectsValues O) {env : Env} {v : Value} :
    HasType O P env v TrueType ↔ v = .BoolV true := by
  rw [hasType_refinement hO hV, holds_iff hO hV]
  constructor
  · rintro ⟨hb, u, hu, hh⟩
    obtain ⟨b, rfl⟩ := hasType_bool.mp hb
    rw [Evals.unique hO hu evals_var] at hh
    simp only [ValueHolds] at hh
    rw [hh]
  · rintro rfl
    exact ⟨hasType_bool.mpr ⟨true, rfl⟩, _, evals_var, rfl⟩

theorem notFree_trueType (x : Id) : NotFree x TrueType := by
  intro tys ps h
  have : pair_type tys tys [] TrueType TrueType = some [] := by
    simp [pair_type, bound, pair_shape, pair_expr, pair_var, join_pairs]
  rw [this] at h
  cases h
  simp

/-- A postcondition, and a call that reads it with the argument for the parameter:
`f(x: {b: Boolean | b}): {r: Unit | x} = ()` and `g(z: {b: Boolean | b}): {r: Unit | z} = f(z)`
are total. The result type of `f` refers to its parameter, and the call in `g` has it with `z`
for `x`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hdf : Defines P "f" [] ["x"] .UnitLiteral)
    (hdg : Defines P "g" [] ["z"] (.FunctionInvocation "f" [] [.Variable "z"])) :
    SigSound O P ((Sig.empty.extend "f"
        (.plain [] ["x"] [TrueType] (.RefinementType "r" .UnitType (.Variable "x")))).extend "g"
        (.plain [] ["z"] [TrueType] (.RefinementType "r" .UnitType (.Variable "z")))) := by
  have hf := sigSound_extend hO hV hT hAd sigSound_empty
    (s := (.plain [] ["x"] [TrueType] (.RefinementType "r" .UnitType (.Variable "x")))) hdf rfl
    (by simp [notFree_trueType]) (C := fun _ _ _ => True)
    (.sub .unit fun env hs _ v hv => ?_)
  · refine sigSound_extend hO hV hT hAd hf
      (s := (.plain [] ["z"] [TrueType] (.RefinementType "r" .UnitType (.Variable "z")))) hdg rfl
      (by simp [notFree_trueType]) (C := fun _ _ _ => True) ?_
    refine Typed.callRename hO hV (zs := ["z"]) (As' := [TrueType])
      (s := (.plain [] ["x"] [TrueType] (.RefinementType "r" .UnitType (.Variable "x"))))
      (by simp [Sig.extend]) rfl
      (by simp) ⟨[.IdPair "x" "z"], by simp [pair_type, bound, pair_shape, pair_expr, pair_var, join_pairs], ?_⟩
      (fun env _ h => h.1.types) (fun env _ _ vs hv => ?_) rfl (Typed.single (.var .head))
      (fun _ => trivial) fun _ _ _ _ _ => trivial
    · simp only [List.mem_cons, List.not_mem_nil, or_false, IdPair.IdPair.injEq]
      rintro a b ⟨rfl, rfl⟩
      exact ⟨0, rfl, rfl⟩
    · cases hv with
      | cons h1 h2 =>
        cases h2
        exact .cons ((hasType_trueType hO hV).mpr ((hasType_trueType hO hV).mp h1)) .nil
  · obtain ⟨env', w, rfl, -, hw⟩ := hs
    have hw' := (hasType_trueType hO hV).mp hw
    subst hw'
    exact (hasType_refinement hO hV).mpr ⟨hv, (holds_iff hO hV).mpr
      ⟨_, evals_var_tail (by decide) evals_var, rfl⟩⟩

/-- A constructor of a monomorphic sort without an invariant, applied to arguments of its
fields' types, which are closed. -/
theorem Typed.adtClosed (hO : O.Sound) (hV : RespectsValues O) {S : Sig}
    {C : Env → Id → List Value → Prop}
    {Φ : Env → Prop} {Γ : List (Id × Ty)} {c s : Id} {fields : List Param} {args : List Expr}
    (hc : Ctor P c s fields) (hs : SortDef P s [] none)
    (hcl : ∀ A ∈ param_types fields, Closed O P A) (hl : args.length = fields.length)
    (ha : ∀ a A, (a, A) ∈ args.zip (param_types fields) → Typed O P S C Φ Γ a A) :
    Typed O P S C Φ Γ (.ADT c [] args) (.ADTType s []) :=
  .adt hc hs (hl.trans (param_types_length _).symm) ha
    (fun _ _ _ _ hv => paramsHaveTypes_closed hO hV hcl hv) fun _ _ _ _ _ _ _ h => by cases h

/-- The selection of a field of a closed type, of a value of a monomorphic sort, where the test
of the field's constructor holds. -/
theorem Typed.fieldClosed {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {e : Expr} {c s s' sel : Id} {inv : Option Id} {fields : List Param}
    {t : Ty} (he : Typed O P S C Φ Γ e (.ADTType s [])) (hs : SortDef P s [] inv)
    (hc : Ctor P c s' fields) (hsel : field_type fields sel = some t) (hcl : Closed O P t)
    (hk : ∀ env, Sat O P Γ env → Φ env → Evals O P env (.IsConstructor e c) (.BoolV true)) :
    Typed O P S C Φ Γ (.ADTSelector e sel) t :=
  .field he hs hc hsel (fun _ _ _ _ _ hw => hcl _ _ _ hw) hk

theorem notFree_adt (x s : Id) : NotFree x (.ADTType s []) := by
  intro tys ps h
  have : pair_type tys tys [] (.ADTType s []) (.ADTType s []) = some [] := by
    simp [pair_type, bound, pair_shape, pair_types, join_pairs, pairs_if]
  rw [this] at h
  cases h
  simp

/-- Data types: with `Opt` a sort of the constructors `None` and `Some(v: Int)`, `Some(3)` is a
value of `Opt`, and `get(o: Opt): Int = if (o is Some) o.v else 0` is total. The selection
`o.v` is typed where the test `o is Some` holds, which the `if` gives its branch. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hsome : Ctor P "Some" "Opt" [.Param "v" .IntegerType]) (hs : SortDef P "Opt" [] none)
    (hdef : Defines P "get" [] ["o"] (.IfExpr (.IsConstructor (.Variable "o") "Some")
      (.ADTSelector (.Variable "o") "v") (.IntegerLiteral 0))) :
    Typed O P Sig.empty (fun _ _ _ => True) (fun _ => True) []
        (.ADT "Some" [] [.IntegerLiteral 3]) (.ADTType "Opt" []) ∧
      SigSound O P (Sig.empty.extend "get" (.plain [] ["o"] [.ADTType "Opt" []] .IntegerType)) := by
  refine ⟨.adtClosed hO hV hsome hs ?_ rfl ?_, sigSound_extend hO hV hT hAd sigSound_empty hdef rfl
    (by simp [notFree_adt]) (C := fun _ _ _ => True)
    (.ite (.isCtor (.var .head))
      (.fieldClosed (.var .head) hs hsome (by simp [field_type]) (Prim.int.closed) fun _ _ h => h.2)
      .int)⟩
  · simp only [param_types, List.mem_singleton]
    rintro A rfl
    exact Prim.int.closed
  · simpa [param_types] using Typed.single (O := O) (P := P) (S := Sig.empty)
      (C := fun _ _ _ => True) (Φ := fun _ => True) (Γ := []) .int

/-- Pattern matching: `get(o: Opt): Int = o match { case Some(x) => x; case None() => 0 }` is
total, where `Some` and `None` are the constructors of `Opt`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hsome : Ctor P "Some" "Opt" [.Param "v" .IntegerType]) (hnone : Ctor P "None" "Opt" [])
    (hctors : ∀ c fs, Ctor P c "Opt" fs → c = "Some" ∨ c = "None")
    (hs : SortDef P "Opt" [] none)
    (hdef : Defines P "get" [] ["o"] (.MatchExpr (.Variable "o")
      ([("Some", ["x"], [.IntegerType], .Variable "x"),
        ("None", [], [], .IntegerLiteral 0)].map ctorCase))) :
    SigSound O P (Sig.empty.extend "get" (.plain [] ["o"] [.ADTType "Opt" []] .IntegerType)) := by
  refine sigSound_extend hO hV hT hAd sigSound_empty hdef rfl (by simp [notFree_adt])
    (C := fun _ _ _ => True) (.match_ (.var .head) hs ?_ ?_ ?_)
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro c xs fs rhs (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · refine ⟨by simp [(Ground.prim .int).notFree], by simp [(Ground.prim .int).notFree], rfl,
        fun fs hc _ _ _ vs hv => ?_⟩
      obtain ⟨-, rfl⟩ := ctor_unique hc hsome
      exact argsHaveTypes_of_params hO hV (fun A hA => by
        simp only [param_types, List.mem_singleton] at hA; subst hA; exact Prim.int.closed) hv
    · refine ⟨by simp, by simp, rfl, fun fs hc _ _ _ vs hv => ?_⟩
      obtain ⟨-, rfl⟩ := ctor_unique hc hnone
      exact argsHaveTypes_of_params hO hV (by simp [param_types]) hv
  · simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro c xs fs rhs (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact .var .head
    · exact .int
  · intro c fs hc
    rcases hctors c fs hc with rfl | rfl
    · exact ⟨_, _, _, List.mem_cons_self⟩
    · exact ⟨_, _, _, List.mem_cons_of_mem _ List.mem_cons_self⟩

/-- A postcondition proved from the body: `inc(x: Int) = (x + 1) ensuring (res => x < res)` has
the refinement type `{res: Int | x < res}`. -/
example (hO : O.Sound) {S : Sig} {C : Env → Id → List Value → Prop} :
    Typed O P S C (fun _ => True) [("x", .IntegerType)]
      (.Ensuring (.Plus (.Variable "x") (.IntegerLiteral 1)) "res"
        (.LessThan (.Variable "x") (.Variable "res")))
      (.RefinementType "res" .IntegerType (.LessThan (.Variable "x") (.Variable "res"))) := by
  refine .ensuring (.plus (.var .head) .int) ?_
  rintro env ⟨env', w, rfl, -, hw⟩ - v hv
  obtain ⟨i, rfl⟩ := hasType_int.mp hw
  have hx : Evals O P (env_bind env' "x" (.IntV i)) (.Variable "x") (.IntV i) := evals_var
  have hv' := Evals.unique hO hv (evals_plus hO hx ⟨0, by rw [eval]⟩)
  subst hv'
  have := evals_lt hO (evals_var_tail (y := "res") (v := .IntV (i + 1)) (by decide) hx)
    (evals_var (env := env_bind env' "x" (.IntV i)) (x := "res") (v := .IntV (i + 1)))
  have h : decide (i < i + 1) = true := decide_eq_true (by omega)
  rwa [h] at this

end

/-- Polymorphic data types: with `Box[T]` a sort of the constructor `Box(v: T)`, `Box[Int](3)`
is a value of `Box[Int]`, and `if (b is Box) b.v else 0` is an integer for `b` of `Box[Int]`. -/
example (hO : O.Sound) (hV : RespectsValues O) {S : Sig} {C : Env → Id → List Value → Prop}
    (hbox : Ctor P "Box" "Box" [.Param "v" (.TypeParameter "T")])
    (hs : SortDef P "Box" ["T"] none) :
    Typed O P S C (fun _ => True) []
        (.ADT "Box" [.IntegerType] [.IntegerLiteral 3]) (.ADTType "Box" [.IntegerType]) ∧
      Typed O P S C (fun _ => True) [("b", .ADTType "Box" [.IntegerType])]
        (.IfExpr (.IsConstructor (.Variable "b") "Box") (.ADTSelector (.Variable "b") "v")
          (.IntegerLiteral 0)) .IntegerType := by
  have lookup_T (env : Env) : lookup_type (env_types (.Env (bind_types ["T"] [.IntegerType]
      (env_types env)) [])) "T" = some (.TypeBinding "T" .IntegerType (env_types env)) := by
    simp [bind_types, env_types, lookup_type]
  refine ⟨.adt hbox hs (As' := [.IntegerType]) rfl ?_ ?_ (fun _ _ _ _ _ _ _ h => by cases h),
    .ite (.isCtor (.var .head))
      (.field (.var .head) hs hbox (t := .TypeParameter "T") (by simp [field_type]) ?_
        fun _ _ h => h.2) .int⟩
  · intro a A h
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact .int
  · intro env _ _ vs hvs
    cases hvs with
    | cons hv hvs =>
      cases hvs
      exact (paramsHaveTypes_cons hO hV).mpr
        ⟨(hasType_typeParameter (lookup_T env)).mpr (Prim.int.hasType_env hv), paramsHaveTypes_nil⟩
  · intro env _ _ vs w hw
    cases vs <;> simp only [field_env, ↓reduceIte] at hw <;>
      exact Prim.int.hasType_env ((hasType_typeParameter (lookup_T env)).mp hw)

/-- Pattern matching on a polymorphic sort: `unbox(b: Box[Int]): Int = b match { case Box(x) =>
x }` is total, where `Box` is the only constructor of `Box[T]`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hbox : Ctor P "Box" "Box" [.Param "v" (.TypeParameter "T")])
    (hctors : ∀ c fs, Ctor P c "Box" fs → c = "Box")
    (hs : SortDef P "Box" ["T"] none)
    (hdef : Defines P "unbox" [] ["b"] (.MatchExpr (.Variable "b")
      ([("Box", ["x"], [.IntegerType], .Variable "x")].map ctorCase))) :
    SigSound O P (Sig.empty.extend "unbox"
      (.plain [] ["b"] [.ADTType "Box" [.IntegerType]] .IntegerType)) := by
  have lookup_T (env : Env) : lookup_type (env_types (.Env (bind_types ["T"] [.IntegerType]
      (env_types env)) [])) "T" = some (.TypeBinding "T" .IntegerType (env_types env)) := by
    simp [bind_types, env_types, lookup_type]
  have hnf : NotFree "b" (.ADTType "Box" [.IntegerType]) := by
    intro tys ps h
    have : pair_type tys tys [] (.ADTType "Box" [.IntegerType]) (.ADTType "Box" [.IntegerType]) =
        some [] := by simp [pair_type, bound, pair_shape, pair_types, join_pairs, pairs_if]
    rw [this] at h
    cases h
    simp
  refine sigSound_extend hO hV hT hAd sigSound_empty hdef rfl (by simp [hnf])
    (C := fun _ _ _ => True) (.match_ (.var .head) hs ?_ ?_ ?_)
  · simp only [List.mem_singleton, Prod.mk.injEq]
    rintro c xs As rhs ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨by simp [(Ground.prim .int).notFree], by simp [(Ground.prim .int).notFree], rfl,
      fun fs hc env _ _ vs hv => ?_⟩
    obtain ⟨-, rfl⟩ := ctor_unique hc hbox
    cases vs with
    | nil =>
      obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs hv
      simp [Oracle.rhsWith] at hqa
    | cons v vs =>
      obtain ⟨h1, h2⟩ := (paramsHaveTypes_cons hO hV).mp hv
      cases vs with
      | nil =>
        exact .cons (Prim.int.hasType_env ((hasType_typeParameter (lookup_T env)).mp h1)) .nil
      | cons _ _ =>
        obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs h2
        simp [Oracle.rhsWith] at hqa
  · simp only [List.mem_singleton, Prod.mk.injEq]
    rintro c xs As rhs ⟨rfl, rfl, rfl, rfl⟩
    exact .var .head
  · intro c fs hc
    obtain rfl := hctors c fs hc
    exact ⟨_, _, _, List.mem_cons_self⟩

/-- Tuples: `(1, true, ())` is a value of `(Int, Boolean, Unit)`, and its second component is a
boolean. -/
example {S : Sig} {C : Env → Id → List Value → Prop} :
    Typed O P S C (fun _ => True) [] (.TupleSelect (.Tuple [.IntegerLiteral 1,
      .BooleanLiteral true, .UnitLiteral]) ((1 : Nat) + 1)) .BooleanType :=
  .select (ts := [.IntegerType, .BooleanType, .UnitType])
    (.tuple rfl (by
      simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.mem_singleton,
        List.not_mem_nil, or_false, Prod.mk.injEq]
      rintro a A (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact .int
      · exact .bool
      · exact .unit)) rfl

end Stainless.Typing
