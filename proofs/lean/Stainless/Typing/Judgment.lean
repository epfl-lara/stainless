/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening
import Stainless.Typing.Tuples
import Stainless.Typing.Base
import Stainless.Typing.Arrows
import Stainless.Typing.Erasure
import Stainless.Typing.Calls
import Stainless.Typing.Instances
import Stainless.Typing.Lambdas

/-!
# The typing judgment

A typing judgment for a first fragment of Stainless's expressions, and its soundness: an
expression that the judgment types evaluates, in every environment of the context, to a value
of the type (`Typed.sound`). The judgment is SystemFR's, on the rules that hold of the
semantics: variables, literals, `let`, `if`, pairs and their projections, lambdas and their
applications, calls to the program's functions, and subsumption, whose side condition is the inclusion of the
types' values. Function types are total, so soundness is stated of programs whose function types
are (`Total`).

The judgment types an expression in the environments of the context of which a condition `Φ`
holds: the conditions of the `if`s around it and the values of its `let`s, SystemFR's path
conditions. A call to a function of the program has the function's signature, from a table of
signatures whose functions are total (`SigSound`, see `Typing/Calls.lean`), where the call is one
that a condition `C` allows. `sigSound_extend` proves the table sound for a function whose body
the judgment types under the signatures of the functions before it, and `sigSound_rec` (see
`Typing/Recursion.lean`) for a group of recursive functions whose calls to the group decrease a
measure, which the path conditions prove.

The rule for lambdas takes a parameter of a type of `Ground` (the primitive types and the
types of functions between such types) and a result type of `Erasable`, which may refer to the
parameter and may be a type of functions: curried and higher-order functions are typed (see
`Typing/Arrows.lean`). An application has the result type where it doesn't refer to the
parameter (`app`), or with the parameter read as the argument where the argument is a variable
(`appVar`), as SystemFR's substitution. A function typed by a lambda is one of the erased type
(`erased`), which a parameter of a type of functions takes and `appFn` applies. Lambdas of several
parameters of types of `Ground` (`lams`) and their applications (`apps`, where the result type
doesn't refer to the parameters) are typed too (see `Typing/Lambdas.lean`).

A context binds its variables most recent first, and a type is read in the environment of its
binding and of the later ones that don't shadow its variables. So a variable has its type under
later bindings that aren't free in it (`HasVar`), and a `let` binds a variable that isn't free
in the two types, as SystemFR's fresh variables.
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The context gives `x` the type `T`, under later bindings that aren't free in `T` and don't
shadow `x`. -/
inductive HasVar : List (Id × Ty) → Id → Ty → Prop
  | head {Γ x T} : HasVar ((x, T) :: Γ) x T
  | tail {Γ x y T U} : x ≠ y → NotFree y T → HasVar Γ x T → HasVar ((y, U) :: Γ) x T

/-- What is known of the environments of a `let`'s body: they bind `x` to the value of `value`
in an environment of which `Φ` holds. -/
def BindLet (Φ : Env → Prop) (O : Oracle) (P : Program) (x : Id) (value : Expr) (env : Env) :
    Prop :=
  ∃ env' a, env = env_bind env' x a ∧ Φ env' ∧ Evals O P env' value a

/-- What is known of the environments of a lambda's body: they bind `x` in an environment of
which `Φ` holds. -/
def BindLam (Φ : Env → Prop) (x : Id) (env : Env) : Prop :=
  ∃ env' v, env = env_bind env' x v ∧ Φ env'

/-- What is known of the environments of the body of a lambda of several parameters: they bind
the parameters in an environment of which `Φ` holds. -/
def BindLams (Φ : Env → Prop) (ps : List Param) (env : Env) : Prop :=
  ∃ tys vars vs bs, bind_all (param_ids ps) vs = .Ok bs ∧ env = .Env tys (append_env bs vars) ∧
    Φ (.Env tys vars)

/-- The typing judgment. `Typed O P S C Φ Γ e T` types `e` in the environments of `Γ` of which
`Φ` holds: `Φ` gathers the conditions of the `if`s and the bindings around `e`, as the path
conditions of SystemFR's typing of recursive functions. A call to a function of the table `S`
is one that `C` allows, from the environments where it is evaluated (the calls of a recursive
function to the functions of its group must decrease a measure, see `Typing/Recursion.lean`). -/
inductive Typed (O : Oracle) (P : Program) (S : Sig) (C : Env → Id → List Value → Prop) :
    (Env → Prop) → List (Id × Ty) → Expr → Ty → Prop
  | var {Φ Γ x T} : HasVar Γ x T → Typed O P S C Φ Γ (.Variable x) T
  | int {Φ Γ i} : Typed O P S C Φ Γ (.IntegerLiteral i) .IntegerType
  | bool {Φ Γ b} : Typed O P S C Φ Γ (.BooleanLiteral b) .BooleanType
  | unit {Φ Γ} : Typed O P S C Φ Γ .UnitLiteral .UnitType
  | let_ {Φ Γ x value body A B} : NotFree x A → NotFree x B → Typed O P S C Φ Γ value A →
      Typed O P S C (BindLet Φ O P x value) ((x, A) :: Γ) body B →
      Typed O P S C Φ Γ (.Let x value body) B
  | ite {Φ Γ c t e T} : Typed O P S C Φ Γ c .BooleanType →
      Typed O P S C (fun env => Φ env ∧ Evals O P env c (.BoolV true)) Γ t T →
      Typed O P S C (fun env => Φ env ∧ Evals O P env c (.BoolV false)) Γ e T →
      Typed O P S C Φ Γ (.IfExpr c t e) T
  | pair {Φ Γ a b A B} : Typed O P S C Φ Γ a A → Typed O P S C Φ Γ b B →
      Typed O P S C Φ Γ (.Tuple [a, b]) (.TupleType [A, B])
  | select {Φ Γ e ts} {i : Nat} {T} : Typed O P S C Φ Γ e (.TupleType ts) → ts[i]? = some T →
      Typed O P S C Φ Γ (.TupleSelect e ((i : Int) + 1)) T
  | lam {Φ Γ x A B body} : Ground A → Erasable B →
      Typed O P S C (BindLam Φ x) ((x, A) :: Γ) body B →
      Typed O P S C Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B)
  | app {Φ Γ f a x A B} : NotFree x B → Typed O P S C Φ Γ f (.PiType [.Param x A] B) →
      Typed O P S C Φ Γ a A → Typed O P S C Φ Γ (.Application f [a]) B
  | appVar {Φ Γ f x z A B B'} : Renames x z B B' →
      Typed O P S C Φ Γ f (.PiType [.Param x A] B) → Typed O P S C Φ Γ (.Variable z) A →
      Typed O P S C Φ Γ (.Application f [.Variable z]) B'
  | appFn {Φ Γ f a A B} : Typed O P S C Φ Γ f (.FunctionType [A] B) → Typed O P S C Φ Γ a A →
      Typed O P S C Φ Γ (.Application f [a]) B
  | lams {Φ Γ ps B body} : GroundParams ps → Erasable B →
      Typed O P S C (BindLams Φ ps) (paramsCtx ps ++ Γ) body B →
      Typed O P S C Φ Γ (.Lambda ps body) (.PiType ps B)
  | apps {Φ Γ f args ps B} : GroundParams ps → (∀ x ∈ param_ids ps, NotFree x B) →
      Typed O P S C Φ Γ f (.PiType ps B) → args.length = ps.length →
      (∀ a A, (a, A) ∈ args.zip (param_types ps) → Typed O P S C Φ Γ a A) →
      Typed O P S C Φ Γ (.Application f args) B
  | erased {Φ Γ e T} : Erasable T → Typed O P S C Φ Γ e T → Typed O P S C Φ Γ e (erase T)
  | call {Φ Γ f tparams tps args As B As' B'} : S f = some (tparams, As, B) →
      args.length = As'.length → (∀ a A, (a, A) ∈ args.zip As' → Typed O P S C Φ Γ a A) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
        ArgsHaveTypes O P (.Env (bind_types tparams tps (env_types env)) []) vs As) →
      (∀ env, Sat O P Γ env → Φ env → ∀ r,
        HasType O P (.Env (bind_types tparams tps (env_types env)) []) r B →
          HasType O P env r B') →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) →
      Typed O P S C Φ Γ (.FunctionInvocation f tps args) B'
  | sub {Φ Γ e T U} : Typed O P S C Φ Γ e T →
      (∀ env, Sat O P Γ env → Φ env → Subtype O P env T U) → Typed O P S C Φ Γ e U
  | weaken {Φ Ψ Γ e T} : (∀ env, Sat O P Γ env → Ψ env → Φ env) → Typed O P S C Φ Γ e T →
      Typed O P S C Ψ Γ e T

section
variable {O : Oracle} {P : Program}

theorem evals_var_tail {env : Env} {x y : Id} {v w : Value} (hxy : x ≠ y)
    (h : Evals O P env (.Variable x) w) : Evals O P (env_bind env y v) (.Variable x) w := by
  obtain ⟨n, hn⟩ := h
  refine ⟨n, ?_⟩
  cases env
  rw [eval] at hn ⊢
  simpa [env_bind, env_vars, lookup_var, hxy] using hn

theorem semTyped_var (hO : O.Sound) (hV : RespectsValues O) : ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty},
    HasVar Γ x T → SemTyped O P Γ (.Variable x) T
  | _, _, _, .head => semTyped_var_head
  | _, _, _, .tail hxy hy h => by
    rintro env ⟨env', v, rfl, hs, -⟩
    obtain ⟨w, hw, ht⟩ := semTyped_var hO hV h env' hs
    exact ⟨w, evals_var_tail hxy hw, hasType_bind hO hV hy ht⟩

/-- Soundness, relative to an invariant `I` of the environments under which the table's calls
that `C` allows are sound: an expression that the judgment types evaluates, in every
environment of the context of which `Φ` and `I` hold, to a value of the type. -/
theorem Typed.soundIn (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    {I : Env → Prop} {C : Env → Id → List Value → Prop} (hS : SigSoundIn O P S I C)
    (hI : Prepends I) {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {T : Ty}
    (h : Typed O P S C Φ Γ e T) : SemTypedIn O P (fun env => Φ env ∧ I env) Γ e T := by
  induction h with
  | var h => exact fun env hs _ => semTyped_var hO hV h env hs
  | int => exact fun _ _ _ => reduces_int
  | bool => exact fun _ _ _ => reduces_bool
  | unit => exact fun _ _ _ => reduces_unit
  | let_ hA hB _ _ ihv ihb =>
    rintro env hs ⟨hφ, hi⟩
    refine reduces_let_weak hO hV hB (ihv env hs ⟨hφ, hi⟩) fun a hav ha => ?_
    exact ihb _ ⟨env, a, rfl, hs, hasType_bind hO hV hA ha⟩
      ⟨⟨env, a, rfl, hφ, hav⟩, hI env _ a hi⟩
  | ite _ _ _ ihc iht ihe =>
    rintro env hs ⟨hφ, hi⟩
    obtain ⟨v, hv, hb⟩ := ihc env hs ⟨hφ, hi⟩
    obtain ⟨b, rfl⟩ := hasType_bool.mp hb
    exact reduces_if hO ⟨b, hv⟩ (fun hc => iht env hs ⟨⟨hφ, hc⟩, hi⟩)
      (fun hc => ihe env hs ⟨⟨hφ, hc⟩, hi⟩)
  | pair _ _ iha ihb =>
    intro env hs hφ
    obtain ⟨va, ha, hA⟩ := iha env hs hφ
    obtain ⟨vb, hb, hB⟩ := ihb env hs hφ
    exact reduces_tuple (evalsList_cons hO ha (evalsList_cons hO hb evalsList_nil))
      (haveTypes_cons.mpr ⟨hA, haveTypes_cons.mpr ⟨hB, haveTypes_nil⟩⟩)
  | select _ hi ih => exact fun env hs hφ => reduces_select (ih env hs hφ) hi
  | lam hA hB _ ih =>
    exact semTyped_lam hO hV hA (notFree_erase _ _) (fun _ _ => hasType_erase hO hB)
      (fun env v h => ⟨⟨env, v, rfl, h.1⟩, hI env _ v h.2⟩) ih
  | appVar hr _ _ ihf iha => exact semTyped_app_var hO hV hT hr ihf iha
  | appFn _ _ ihf iha => exact semTyped_app_fn hO hT ihf iha
  | lams hg hB _ ih =>
    exact semTyped_lams hO hV hg (fun x => notFree_erase x _) (fun _ _ => hasType_erase hO hB)
      (fun tys vars vs bs h hbs => ⟨⟨tys, vars, vs, bs, hbs, rfl, h.1⟩, hI.append h.2 bs⟩) ih
  | apps hg hx _ hl _ ihf iha => exact semTyped_apps hO hV hT hg hx ihf hl iha
  | erased hT' _ ih =>
    exact fun env hs hφ => (ih env hs hφ).imp fun _ h => ⟨h.1, hasType_erase hO hT' h.2⟩
  | app hx _ _ ihf iha => exact semTyped_app hO hV hT hx ihf iha
  | call hf hl _ hA hB hc iha =>
    exact semTyped_call hO hS (fun _ h => h.2) hf hl iha (fun env hs h => hA env hs h.1)
      (fun env hs h => hB env hs h.1) fun env hs h => hc env hs h.1
  | sub _ hsub ih => exact fun env hs hφ => reduces_sub (ih env hs hφ) (hsub env hs hφ.1)
  | weaken hΦ _ ih => exact fun env hs hφ => ih env hs ⟨hΦ env hs hφ.1, hφ.2⟩

/-- Soundness: an expression that the judgment types evaluates, in every environment of the
context of which `Φ` holds, to a value of the type. -/
theorem Typed.sound (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    (hS : SigSound O P S) {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : Typed O P S C Φ Γ e T) :
    SemTypedIn O P Φ Γ e T := fun env hs hφ =>
  h.soundIn hO hV hT (I := fun _ => True) hS.in (fun _ _ _ _ => trivial) env hs ⟨hφ, trivial⟩

/-- Soundness in every environment of the context. -/
theorem Typed.sound' (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    (hS : SigSound O P S) {C : Env → Id → List Value → Prop} {Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (h : Typed O P S C (fun _ => True) Γ e T) : SemTyped O P Γ e T :=
  fun env hs => h.sound hO hV hT hS env hs trivial

/-- The identity on integers, applied to a literal, is typed. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x : Id} {i : Int} :
    Typed O P S C Φ [] (.Application (.Lambda [.Param x .IntegerType] (.Variable x))
      [.IntegerLiteral i]) .IntegerType :=
  .app ((Ground.prim .int).notFree x)
    (.lam (.prim .int) (.same (Ground.prim .int).erase) (.var .head)) .int

/-- A curried function is typed: the first projection of two integers. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x y : Id} (hxy : x ≠ y) :
    Typed O P S C Φ [] (.Lambda [.Param x .IntegerType] (.Lambda [.Param y .IntegerType] (.Variable x)))
      (.PiType [.Param x .IntegerType] (.PiType [.Param y .IntegerType] .IntegerType)) :=
  .lam (.prim .int) (.pi (.prim .int))
    (.lam (.prim .int) (.same (Ground.prim .int).erase)
      (.var (.tail hxy ((Ground.prim .int).notFree y) .head)))

/-- A higher-order function is typed, and applied to a lambda: `(λf. f 1) (λx. x)`. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {f x : Id} :
    Typed O P S C Φ [] (.Application
      (.Lambda [.Param f (.FunctionType [.IntegerType] .IntegerType)]
        (.Application (.Variable f) [.IntegerLiteral 1]))
      [.Lambda [.Param x .IntegerType] (.Variable x)]) .IntegerType :=
  .app ((Ground.prim .int).notFree f)
    (.lam (.fn (.prim .int) (.prim .int)) (.same (Ground.prim .int).erase)
      (.appFn (.var .head) .int))
    (.erased (.pi (.prim .int)) (.lam (.prim .int) (.same (Ground.prim .int).erase) (.var .head)))

theorem ArgsHaveTypes.prim {env env' : Env} : ∀ {vs : List Value} {As : List Ty},
    (∀ A ∈ As, Prim A) → ArgsHaveTypes O P env vs As → ArgsHaveTypes O P env' vs As
  | _, _, _, .nil => .nil
  | _, _, hp, .cons hv hvs =>
    .cons ((hp _ List.mem_cons_self).hasType_env hv)
      (ArgsHaveTypes.prim (fun A hA => hp A (List.mem_cons_of_mem _ hA)) hvs)

/-- The types `As'` are the same as `As` up to the instantiation of the type parameters. -/
inductive ArgsInst (tparams : List Id) (tps : List Ty) : List Ty → List Ty → Prop
  | nil : ArgsInst tparams tps [] []
  | cons {A' A As' As} : (∀ tenv, Instance.TR .none tenv A' (bind_types tparams tps tenv) A) →
      ArgsInst tparams tps As' As → ArgsInst tparams tps (A' :: As') (A :: As)

theorem ArgsInst.hasTypes (hO : O.Sound) (hR : Instance.RespectsInstances O)
    (hP : Instance.NoModel P) {tparams : List Id} {tps : List Ty} {tys : List TypeBinding}
    {vars : List Binding} : ∀ {As' As : List Ty} {vs : List Value}, ArgsInst tparams tps As' As →
      ArgsHaveTypes O P (.Env tys vars) vs As' →
      ArgsHaveTypes O P (.Env (bind_types tparams tps tys) []) vs As
  | _, _, _, .nil, .nil => .nil
  | _, _, _, .cons hA hAs, .cons hv hvs =>
    .cons (hasType_of_caller hO hR hP (hA tys) hv) (ArgsInst.hasTypes hO hR hP hAs hvs)

/-- Typed arguments, from a typed argument. -/
theorem Typed.single {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {a : Expr} {A : Ty} (h : Typed O P S C Φ Γ a A) :
    ∀ a' A', (a', A') ∈ [a].zip [A] → Typed O P S C Φ Γ a' A' := by
  simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, Prod.mk.injEq]
  rintro _ _ ⟨rfl, rfl⟩
  exact h

/-- A call to a monomorphic function of primitive types has the signature's types. -/
theorem Typed.callPrim {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {f : Id} {tps : List Ty} {args : List Expr} {As : List Ty} {B : Ty}
    (hf : S f = some ([], As, B)) (hAs : ∀ A ∈ As, Prim A) (hB : Prim B)
    (hl : args.length = As.length) (ha : ∀ a A, (a, A) ∈ args.zip As → Typed O P S C Φ Γ a A)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps args) B :=
  .call hf hl ha (fun _ _ _ _ hv => hv.prim hAs) (fun _ _ _ _ hr => hB.hasType_env hr) hc

/-- A call to a polymorphic function has the signature's types with the type arguments for the
type parameters, as SystemFR's application of a type abstraction: the arguments' types `As'` are
the parameter types `As`, and the result type `B` is `B'`, up to that instantiation (`TR`). -/
theorem Typed.callInst (hO : O.Sound) (hR : Instance.RespectsInstances O)
    (hP : Instance.NoModel P) {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {f : Id} {tparams : List Id} {tps : List Ty} {args : List Expr}
    {As As' : List Ty} {B B' : Ty} (hf : S f = some (tparams, As, B))
    (hAs : ArgsInst tparams tps As' As)
    (hB : ∀ tenv, Instance.TR .none (bind_types tparams tps tenv) B tenv B')
    (hl : args.length = As'.length) (ha : ∀ a A, (a, A) ∈ args.zip As' → Typed O P S C Φ Γ a A)
    (hc : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) :
    Typed O P S C Φ Γ (.FunctionInvocation f tps args) B' := by
  refine .call hf hl ha (fun env _ _ vs hv => ?_) (fun env _ _ r hr => ?_) hc
  · obtain ⟨tys, vars⟩ := env
    exact hAs.hasTypes hO hR hP hv
  · obtain ⟨tys, vars⟩ := env
    exact Instance.hasType_instance hO hR hP (hB tys) (Instance.VRT.none _ _) hr

/-- The environment of a function's body: its parameters bound to values. -/
def Root (params : List Id) (env : Env) : Prop :=
  ∃ tys vs bs, bind_all params vs = .Ok bs ∧ env = .Env tys bs

/-- A lambda of two parameters, applied: `(λ(x: Int, y: Boolean). y)(1, true)`. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x y : Id} (hyx : y ≠ x) :
    Typed O P S C Φ [] (.Application
      (.Lambda [.Param x .IntegerType, .Param y .BooleanType] (.Variable y))
      [.IntegerLiteral 1, .BooleanLiteral true]) .BooleanType := by
  have hg : GroundParams [.Param x .IntegerType, .Param y .BooleanType] :=
    .cons (.prim .int) (.cons (.prim .bool) .nil)
  refine .apps hg (fun z _ => (Ground.prim .bool).notFree z)
    (.lams hg (.same (Ground.prim .bool).erase)
      (.var (.tail hyx ((Ground.prim .bool).notFree x) .head))) rfl ?_
  simp only [param_types, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .int
  · exact .bool

/-- A function whose body the judgment types, under the signatures of the functions defined
before it, is total at its signature: the table extended with it is sound. Functions that don't
call each other recursively get their signatures this way, in the order of their definitions. -/
theorem sigSound_extend (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    (hS : SigSound O P S) {f : Id} {tparams params : List Id} {body : Expr} {As : List Ty}
    {B : Ty} (hdef : Defines P f tparams params body) (hl : params.length = As.length)
    (hxA : ∀ x ∈ params, ∀ A ∈ As, NotFree x A) (hx : ∀ x ∈ params, NotFree x B)
    {C : Env → Id → List Value → Prop} (hb : Typed O P S C (Root params) (params.zip As) body B) :
    SigSound O P (S.extend f tparams As B) := by
  intro g tparams' As' B' hg
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl, rfl⟩ := hg
    intro tps tenv vs hv
    obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans hv.length_eq.symm)
    exact call_of_reduces hO hV hdef hx hbs tps tenv
      (hb.sound hO hV hT hS _ (sat_of_bind_all hO hV hbs hxA hv) ⟨_, vs, bs, hbs, rfl⟩)
  · simp only [Sig.extend, hgf, ↓reduceIte] at hg
    exact hS g tparams' As' B' hg

/-- The identity on integers, defined as a function of the program, is total, and a call to it
is typed. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x : Id}
    (hdef : Defines P f [] [x] (.Variable x)) :
    SigSound O P (Sig.empty.extend f [] [.IntegerType] .IntegerType) ∧
      Typed O P (Sig.empty.extend f [] [.IntegerType] .IntegerType) (fun _ _ _ => True)
        (fun _ => True) [] (.FunctionInvocation f [] [.IntegerLiteral 3]) .IntegerType :=
  ⟨sigSound_extend hO hV hT sigSound_empty hdef rfl
      (by simp [(Ground.prim .int).notFree x]) (by simp [(Ground.prim .int).notFree x])
      (C := fun _ _ _ => True) (.var .head),
    .callPrim (by simp [Sig.extend]) (by simp; exact .int) .int rfl (Typed.single .int)
      fun _ _ _ _ _ => trivial⟩

/-- A function of two parameters, `snd(x: Int, y: Boolean): Boolean = y`, is total, and a call to
it is typed. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x y : Id} (hxy : y ≠ x)
    (hdef : Defines P f [] [x, y] (.Variable y)) :
    SigSound O P (Sig.empty.extend f [] [.IntegerType, .BooleanType] .BooleanType) ∧
      Typed O P (Sig.empty.extend f [] [.IntegerType, .BooleanType] .BooleanType)
        (fun _ _ _ => True) (fun _ => True) []
        (.FunctionInvocation f [] [.IntegerLiteral 1, .BooleanLiteral true]) .BooleanType := by
  refine ⟨sigSound_extend hO hV hT sigSound_empty hdef rfl ?_ ?_ (C := fun _ _ _ => True)
      (.var (.tail hxy ((Ground.prim .bool).notFree x) .head)), ?_⟩
  · simp [(Ground.prim .int).notFree, (Ground.prim .bool).notFree]
  · simp [(Ground.prim .bool).notFree]
  · refine .callPrim (As := [.IntegerType, .BooleanType]) (by simp [Sig.extend]) ?_ .bool rfl ?_ fun _ _ _ _ _ => trivial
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
    (hR : Instance.RespectsInstances O) (hP : Instance.NoModel P) {f x T : Id}
    (hdef : Defines P f [T] [x] (.Variable x)) :
    SigSound O P (Sig.empty.extend f [T] [.TypeParameter T] (.TypeParameter T)) ∧
      Typed O P (Sig.empty.extend f [T] [.TypeParameter T] (.TypeParameter T))
        (fun _ _ _ => True) (fun _ => True) []
        (.FunctionInvocation f [.IntegerType] [.IntegerLiteral 3]) .IntegerType := by
  refine ⟨sigSound_extend hO hV hT sigSound_empty hdef rfl
      (by simp [notFree_typeParameter]) (by simp [notFree_typeParameter])
      (C := fun _ _ _ => True) (.var .head),
    .callInst hO hR hP (tparams := [T]) (As := [.TypeParameter T]) (B := .TypeParameter T)
      (by simp [Sig.extend]) (.cons (fun tenv => ?_) .nil) (fun tenv => ?_) rfl
      (Typed.single .int) fun _ _ _ _ _ => trivial⟩
  · exact tr_to_arg (by simp [bind_types, lookup_type]) (by simp [erase]) _
  · exact tr_of_arg (by simp [bind_types, lookup_type]) (by simp [erase]) _

end

end Stainless.Typing
