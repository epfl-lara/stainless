/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening
import Stainless.Typing.Tuples
import Stainless.Typing.Base
import Stainless.Typing.Arrows
import Stainless.Typing.Erasure
import Stainless.Typing.Calls
import Stainless.Typing.Instances
import Stainless.Typing.Lambdas
import Stainless.Typing.Data
import Stainless.Typing.Operators

/-!
# The typing judgment

A typing judgment for a first fragment of Stainless's expressions, and its soundness: an
expression that the judgment types evaluates, in every environment of the context, to a value
of the type (`Typed.sound`). The judgment is SystemFR's, on the rules that hold of the
semantics: variables, literals, `let`, `if`, pairs and their projections, lambdas and their
applications, calls to the program's functions, the values of data types (constructors,
constructor tests, and fields selected where the test of their constructor holds, see
`Typing/Data.lean`), and subsumption, whose side condition is the inclusion of the
types' values. Function types are total, so soundness is stated of programs whose function types
are (`Total`).

The judgment types an expression in the environments of the context of which a condition `Φ`
holds: the conditions of the `if`s around it and the values of its `let`s, SystemFR's path
conditions. A call to a function of the program has the function's signature, from a table of
signatures whose functions are total (`SigSound`, see `Typing/Calls.lean`), where the call is one
that a condition `C` allows, and whose types the signature's give (see `Typing/Programs.lean`).
`sigSound_extend` proves the table sound for a function whose body the judgment types under the
signatures of the functions before it, and `sigSound_rec` (see `Typing/Recursion.lean`) for a group
of recursive functions whose calls to the group decrease a measure, which the path conditions
prove.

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
  | tuple {Φ Γ es ts} : es.length = ts.length →
      (∀ a A, (a, A) ∈ es.zip ts → Typed O P S C Φ Γ a A) →
      Typed O P S C Φ Γ (.Tuple es) (.TupleType ts)
  | annotated {Φ Γ e T} : Typed O P S C Φ Γ e T → Typed O P S C Φ Γ (.Annotated e) T
  | decreases {Φ Γ e T} : Typed O P S C Φ Γ e T → Typed O P S C Φ Γ (.Decreases e) T
  | select {Φ Γ e ts} {i : Nat} {T} : Typed O P S C Φ Γ e (.TupleType ts) → ts[i]? = some T →
      Typed O P S C Φ Γ (.TupleSelect e ((i : Int) + 1)) T
  | lam {Φ Γ x A B body} : Ground A → Erasable B → ShapeTyped O P A →
      TypedShape O P (erase B) → Typed O P S C (BindLam Φ x) ((x, A) :: Γ) body B →
      LamAdmissible O P [.Param x A] body (.PiType [.Param x A] B) →
      Typed O P S C Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B)
  | lamGen {Φ Γ x A B body} : NotFree x A →
      (∀ env, Sat O P Γ env → Φ env → ∀ v,
        ParamsMayHaveTypes O P env [v] [.Param x A] → HasType O P env v A) →
      (∀ env, Sat O P Γ env → Φ env → ∀ v r,
        MayHaveTypes O P (.Env [] (env_vars env)) [v] [erase (O.resolve (env_types env) A)] →
        EvalsH O P (env_bind env x v) body r →
        HasType O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) B))) →
      (∀ env, Sat O P Γ env → Φ env → ∀ v r,
        MayHaveShapes O P (.Env [] (env_vars env)) [v] [erase (O.resolve (env_types env) A)] →
        EvalsH O P (env_bind env x v) body r →
        HasShape O P (.Env [] (env_vars env)) r (erase (O.resolve (env_types env) B))) →
      Typed O P S C (BindLam Φ x) ((x, A) :: Γ) body B →
      LamAdmissible O P [.Param x A] body (.PiType [.Param x A] B) →
      Typed O P S C Φ Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B)
  | app {Φ Γ f a x A B} : NotFree x B → Typed O P S C Φ Γ f (.PiType [.Param x A] B) →
      Typed O P S C Φ Γ a A → Typed O P S C Φ Γ (.Application f [a]) B
  | appVar {Φ Γ f x z A B B'} : Renames x z B B' →
      Typed O P S C Φ Γ f (.PiType [.Param x A] B) → Typed O P S C Φ Γ (.Variable z) A →
      Typed O P S C Φ Γ (.Application f [.Variable z]) B'
  | appFn {Φ Γ f a A B} : Typed O P S C Φ Γ f (.FunctionType [A] B) → Typed O P S C Φ Γ a A →
      Typed O P S C Φ Γ (.Application f [a]) B
  | lams {Φ Γ ps B body} : GroundParams ps → Erasable B →
      (∀ A ∈ param_types ps, ShapeTyped O P A) → TypedShape O P (erase B) →
      Typed O P S C (BindLams Φ ps) (paramsCtx ps ++ Γ) body B →
      LamAdmissible O P ps body (.PiType ps B) →
      Typed O P S C Φ Γ (.Lambda ps body) (.PiType ps B)
  | apps {Φ Γ f args ps B} : GroundParams ps → (∀ x ∈ param_ids ps, NotFree x B) →
      Typed O P S C Φ Γ f (.PiType ps B) → args.length = ps.length →
      (∀ a A, (a, A) ∈ args.zip (param_types ps) → Typed O P S C Φ Γ a A) →
      Typed O P S C Φ Γ (.Application f args) B
  | adt {Φ Γ c s fields tparams inv targs As' args} : Ctor P c s fields →
      SortDef P s tparams inv → args.length = As'.length →
      (∀ a A, (a, A) ∈ args.zip As' → Typed O P S C Φ Γ a A) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
        ParamsHaveTypes O P (.Env (bind_types tparams targs (env_types env)) []) vs fields) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs →
        ArgsHaveTypes O P env vs As' → ∀ f, inv = some f →
          InvariantHolds O P f targs (env_types env) (adtValue O env c targs vs)) →
      Typed O P S C Φ Γ (.ADT c targs args) (.ADTType s targs)
  | isCtor {Φ Γ e c s args} : Typed O P S C Φ Γ e (.ADTType s args) →
      Typed O P S C Φ Γ (.IsConstructor e c) .BooleanType
  | field {Φ Γ e c s s' sel tparams targs inv fields t T'} :
      Typed O P S C Φ Γ e (.ADTType s targs) → SortDef P s tparams inv → Ctor P c s' fields →
      field_type fields sel = some t →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs w,
        HasType O P (field_env (.Env (bind_types tparams targs (env_types env)) []) fields vs sel)
          w t → HasType O P env w T') →
      (∀ env, Sat O P Γ env → Φ env → Evals O P env (.IsConstructor e c) (.BoolV true)) →
      Typed O P S C Φ Γ (.ADTSelector e sel) T'
  | match_ {Φ Γ e s tparams targs inv T} {cs : List (Id × List Id × List Ty × Expr)} :
      Typed O P S C Φ Γ e (.ADTType s targs) → SortDef P s tparams inv →
      (∀ c xs As rhs, (c, xs, As, rhs) ∈ cs → (∀ x ∈ xs, NotFree x T) ∧
        (∀ A ∈ As, ∀ x ∈ xs, NotFree x A) ∧ xs.length = As.length ∧
        ∀ fs, Ctor P c s fs → ∀ env, Sat O P Γ env → Φ env → ∀ vs,
          ParamsHaveTypes O P (.Env (bind_types tparams targs (env_types env)) []) vs fs →
          ArgsHaveTypes O P env vs As) →
      (∀ c xs As rhs, (c, xs, As, rhs) ∈ cs →
        Typed O P S C (BindCase Φ O P e c xs) (xs.zip As ++ Γ) rhs T) →
      (∀ c fs, Ctor P c s fs → ∃ xs As rhs, (c, xs, As, rhs) ∈ cs) →
      Typed O P S C Φ Γ (.MatchExpr e (cs.map ctorCase)) T
  | plus {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.Plus a b) .IntegerType
  | minus {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.Minus a b) .IntegerType
  | times {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.Times a b) .IntegerType
  | lt {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.LessThan a b) .BooleanType
  | gt {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.GreaterThan a b) .BooleanType
  | le {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.LessEquals a b) .BooleanType
  | ge {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.GreaterEquals a b) .BooleanType
  | eqInt {Φ Γ a b} : Typed O P S C Φ Γ a .IntegerType → Typed O P S C Φ Γ b .IntegerType →
      Typed O P S C Φ Γ (.Equals a b) .BooleanType
  | eqBool {Φ Γ a b} : Typed O P S C Φ Γ a .BooleanType → Typed O P S C Φ Γ b .BooleanType →
      Typed O P S C Φ Γ (.Equals a b) .BooleanType
  | and {Φ Γ es} : (∀ pre e post, es = pre ++ e :: post →
        Typed O P S C (fun env => Φ env ∧ AllEval O P pre true env) Γ e .BooleanType) →
      Typed O P S C Φ Γ (.And es) .BooleanType
  | or {Φ Γ es} : (∀ pre e post, es = pre ++ e :: post →
        Typed O P S C (fun env => Φ env ∧ AllEval O P pre false env) Γ e .BooleanType) →
      Typed O P S C Φ Γ (.Or es) .BooleanType
  | implies {Φ Γ a b} : Typed O P S C Φ Γ a .BooleanType →
      Typed O P S C (fun env => Φ env ∧ Evals O P env a (.BoolV true)) Γ b .BooleanType →
      Typed O P S C Φ Γ (.Implies a b) .BooleanType
  | not {Φ Γ a} : Typed O P S C Φ Γ a .BooleanType → Typed O P S C Φ Γ (.Not a) .BooleanType
  | assert {Φ Γ p body T} : (∀ env, Sat O P Γ env → Φ env → Evals O P env p (.BoolV true)) →
      Typed O P S C (fun env => Φ env ∧ Evals O P env p (.BoolV true)) Γ body T →
      Typed O P S C Φ Γ (.Assert p body) T
  | require {Φ Γ p body T} : (∀ env, Sat O P Γ env → Φ env → Evals O P env p (.BoolV true)) →
      Typed O P S C (fun env => Φ env ∧ Evals O P env p (.BoolV true)) Γ body T →
      Typed O P S C Φ Γ (.Require p body) T
  | assume {Φ Γ p body T} : (∀ env, Sat O P Γ env → Φ env → Evals O P env p (.BoolV true)) →
      Typed O P S C (fun env => Φ env ∧ Evals O P env p (.BoolV true)) Γ body T →
      Typed O P S C Φ Γ (.Assume p body) T
  | ensuring {Φ Γ body res post T} : Typed O P S C Φ Γ body T →
      (∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env body v →
        Evals O P (env_bind env res v) post (.BoolV true)) →
      Typed O P S C Φ Γ (.Ensuring body res post) (.RefinementType res T post)
  | refine {Φ Γ e x A p} : Typed O P S C Φ Γ e A →
      (∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env e v → Holds O P (env_bind env x v) p) →
      Typed O P S C Φ Γ e (.RefinementType x A p)
  | unrefine {Φ Γ e x A p} : Typed O P S C Φ Γ e (.RefinementType x A p) → Typed O P S C Φ Γ e A
  | dpair {Φ Γ a b x A B} : Typed O P S C Φ Γ a A → Typed O P S C Φ Γ b B → NotFree x B →
      Typed O P S C Φ Γ (.Tuple [a, b]) (.SigmaType [.Param x A] B)
  | fst {Φ Γ e x A ps B} : Typed O P S C Φ Γ e (.SigmaType (.Param x A :: ps) B) →
      Typed O P S C Φ Γ (.TupleSelect e 1) A
  | snd {Φ Γ e x A B} : Typed O P S C Φ Γ e (.SigmaType [.Param x A] B) → NotFree x B →
      Typed O P S C Φ Γ (.TupleSelect e 2) B
  | erased {Φ Γ e T} : Erasable T → Typed O P S C Φ Γ e T → Typed O P S C Φ Γ e (erase T)
  | call {Φ Γ f s tps args As' B'} : S f = some s →
      args.length = As'.length → (∀ a A, (a, A) ∈ args.zip As' → Typed O P S C Φ Γ a A) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
        ArgsHaveTypes O P (.Env (bind_types s.tparams tps (env_types env)) []) vs s.types) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs bs r, EvalsList O P env args vs →
        bind_all s.params vs = .Ok bs →
        HasType O P (.Env (bind_types s.tparams tps (env_types env)) bs) r s.result →
          HasType O P env r B') →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs bs, EvalsList O P env args vs →
        bind_all s.params vs = .Ok bs →
        s.pre (.Env (bind_types s.tparams tps (env_types env)) bs)) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs → C env f vs) →
      Typed O P S C Φ Γ (.FunctionInvocation f tps args) B'
  | op {Φ Γ e args As T} : args.length = As.length →
      (∀ a A, (a, A) ∈ args.zip As → Typed O P S C Φ Γ a A) →
      (∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs →
        ArgsHaveTypes O P env vs As → Reduces O P env e T) →
      Typed O P S C Φ Γ e T
  | sub {Φ Γ e T U} : Typed O P S C Φ Γ e T →
      (∀ env, Sat O P Γ env → Φ env → Subtype O P env T U) → Typed O P S C Φ Γ e U
  | absurd {Φ Γ e T} : (∀ env, Sat O P Γ env → Φ env → False) → Typed O P S C Φ Γ e T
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

theorem semTyped_var (hO : O.Sound) (hV : RespectsValues O) :
    ∀ {Γ : List (Id × Ty)} {x : Id} {T : Ty},
    HasVar Γ x T → SemTyped O P Γ (.Variable x) T
  | _, _, _, .head => semTyped_var_head
  | _, _, _, .tail hxy hy h => by
    rintro env ⟨env', v, rfl, hs, -⟩
    obtain ⟨w, hw, ht⟩ := semTyped_var hO hV h env' hs
    exact ⟨w, evals_var_tail hxy hw, hasType_bind hO hV hy ht⟩

/-- Soundness, relative to an invariant `I` of the environments under which the table's calls
that `C` allows are sound: an expression that the judgment types evaluates, in every
environment of the context of which `Φ` and `I` hold, to a value of the type. -/
theorem Typed.soundIn (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {S : Sig}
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
  | tuple hl _ ih =>
    intro env hs hφ
    obtain ⟨vs, hvs, hts⟩ := reduces_args hO hl fun a A h => ih a A h env hs hφ
    exact reduces_tuple hvs hts.haveTypes
  | annotated _ ih =>
    intro env hs hφ
    obtain ⟨v, ⟨n, hn⟩, hv⟩ := ih env hs hφ
    exact ⟨v, ⟨n, by rw [eval]; exact hn⟩, hv⟩
  | decreases _ ih =>
    intro env hs hφ
    obtain ⟨v, ⟨n, hn⟩, hv⟩ := ih env hs hφ
    exact ⟨v, ⟨n, by rw [eval]; exact hn⟩, hv⟩
  | select _ hi ih => exact fun env hs hφ => reduces_select (ih env hs hφ) hi
  | lam hA hB hsA hsB _ hadm ih =>
    exact semTyped_lam hO hV hAd hA hB hsA hsB
      (fun env v h => ⟨⟨env, v, rfl, h.1⟩, hI env _ v h.2⟩) ih hadm
  | lamGen hxA hdec herased hshape _ hadm ih =>
    exact semTyped_lamGen hO hV hxA (fun env hs h => hdec env hs h.1)
      (fun env hs h => herased env hs h.1) (fun env hs h => hshape env hs h.1)
      (fun env v h => ⟨⟨env, v, rfl, h.1⟩, hI env _ v h.2⟩) ih hadm
  | appVar hr _ _ ihf iha => exact semTyped_app_var hO hV hT hr ihf iha
  | appFn _ _ ihf iha => exact semTyped_app_fn hO hT ihf iha
  | lams hg hB hsA hsB _ hadm ih =>
    exact semTyped_lams (hAd := hAd) hO hV hg hB hsA hsB
      (fun tys vars vs bs h hbs => ⟨⟨tys, vars, vs, bs, hbs, rfl, h.1⟩, hI.append h.2 bs⟩) ih hadm
  | apps hg hx _ hl _ ihf iha => exact semTyped_apps hO hV hT hg hx ihf hl iha
  | adt hc hs hl _ hf hinv ih =>
    exact semTyped_adt hO hc hs hl ih (fun env hs' h => hf env hs' h.1)
      fun env hs' h => hinv env hs' h.1
  | isCtor _ ih => exact semTyped_isCtor ih
  | field _ hs hc hsel hT hk ih =>
    exact semTyped_field hO ih hs hc hsel (fun env hs' h => hT env hs' h.1)
      fun env hs' h => hk env hs' h.1
  | match_ _ hs hctor _ hexh ihe ihr =>
    refine semTyped_match hO hV ihe hs (fun c xs As rhs hm => ?_) ihr
      (fun c xs tys vars tps vs bs h hv hbs =>
        ⟨⟨tys, vars, tps, vs, bs, rfl, h.1, hv, hbs⟩, hI.append h.2 bs⟩) hexh
    obtain ⟨hx, hxA, hl, hf⟩ := hctor c xs As rhs hm
    exact ⟨hx, hxA, hl, fun fs hc env hs' h => hf fs hc env hs' h.1⟩
  | plus _ _ iha ihb => exact semTyped_plus hO iha ihb
  | minus _ _ iha ihb => exact semTyped_minus hO iha ihb
  | times _ _ iha ihb => exact semTyped_times hO iha ihb
  | lt _ _ iha ihb => exact semTyped_lt hO iha ihb
  | gt _ _ iha ihb =>
    exact semTyped_intOp hO .GreaterThan _ _ (fun _ _ _ => evals_gt hO)
      (fun _ _ _ => hasType_bool.mpr ⟨_, rfl⟩) iha ihb
  | le _ _ iha ihb =>
    exact semTyped_intOp hO .LessEquals _ _ (fun _ _ _ => evals_le hO)
      (fun _ _ _ => hasType_bool.mpr ⟨_, rfl⟩) iha ihb
  | ge _ _ iha ihb =>
    exact semTyped_intOp hO .GreaterEquals _ _ (fun _ _ _ => evals_ge hO)
      (fun _ _ _ => hasType_bool.mpr ⟨_, rfl⟩) iha ihb
  | eqInt _ _ iha ihb =>
    exact semTyped_intOp hO .Equals _ _ (fun _ _ _ => evals_equals_int hO)
      (fun _ _ _ => hasType_bool.mpr ⟨_, rfl⟩) iha ihb
  | eqBool _ _ iha ihb =>
    exact semTyped_boolOp _ _ (fun _ _ _ => evals_equals_bool hO) iha ihb
  | and _ ih =>
    exact semTyped_andN hO fun pre e post h env hs hφ =>
      ih pre e post h env hs ⟨⟨hφ.1.1, hφ.2⟩, hφ.1.2⟩
  | or _ ih =>
    exact semTyped_orN hO fun pre e post h env hs hφ =>
      ih pre e post h env hs ⟨⟨hφ.1.1, hφ.2⟩, hφ.1.2⟩
  | implies _ _ iha ihb =>
    exact semTyped_implies hO iha fun env hs hφ => ihb env hs ⟨⟨hφ.1.1, hφ.2⟩, hφ.1.2⟩
  | not _ iha => exact semTyped_not hO iha
  | assert hp _ ih =>
    exact semTyped_contract (fun _ _ hp hr => evals_assert hO hp hr)
      (fun env hs h => hp env hs h.1) (fun _ h hp => ⟨⟨h.1, hp⟩, h.2⟩) ih
  | require hp _ ih =>
    exact semTyped_contract (fun _ _ hp hr => evals_require hO hp hr)
      (fun env hs h => hp env hs h.1) (fun _ h hp => ⟨⟨h.1, hp⟩, h.2⟩) ih
  | assume hp _ ih =>
    exact semTyped_contract (fun _ _ hp hr => evals_assume hO hp hr)
      (fun env hs h => hp env hs h.1) (fun _ h hp => ⟨⟨h.1, hp⟩, h.2⟩) ih
  | ensuring _ hp ih => exact semTyped_ensuring hO ih fun env hs h => hp env hs h.1
  | refine _ hp ih => exact semTyped_refine ih fun env hs h => hp env hs h.1
  | unrefine _ ih => exact semTyped_unrefine ih
  | dpair _ _ hx iha ihb =>
    intro env hs hφ
    obtain ⟨va, hva, hA⟩ := iha env hs hφ
    obtain ⟨vb, hvb, hB⟩ := ihb env hs hφ
    exact reduces_pair hO hva hA hvb (hasType_bind hO hV hx hB)
  | fst _ ih => exact fun env hs hφ => reduces_first (ih env hs hφ)
  | snd _ hx ih =>
    intro env hs hφ
    obtain ⟨a, r, -, hr, -, hB⟩ := reduces_second (ih env hs hφ)
    exact ⟨r, hr, hasType_of_bind hO hV hx hB⟩
  | erased hT' _ ih =>
    exact fun env hs hφ => (ih env hs hφ).imp fun _ h => ⟨h.1, hasType_ground hO hV hT' hAd h.2⟩
  | app hx _ _ ihf iha => exact semTyped_app hO hV hT hx ihf iha
  | call hf hl _ hA hB hP hc iha =>
    exact semTyped_call hO hS (fun _ h => h.2) hf hl iha (fun env hs h => hA env hs h.1)
      (fun env hs h => hB env hs h.1) (fun env hs h => hP env hs h.1) fun env hs h => hc env hs h.1
  | op hl _ hr ih =>
    intro env hs hφ
    obtain ⟨vs, hvs, hts⟩ := reduces_args hO hl fun a A h => ih a A h env hs hφ
    exact hr env hs hφ.1 vs hvs hts
  | sub _ hsub ih => exact fun env hs hφ => reduces_sub (ih env hs hφ) (hsub env hs hφ.1)
  | absurd h => exact fun env hs hφ => (h env hs hφ.1).elim
  | weaken hΦ _ ih => exact fun env hs hφ => ih env hs ⟨hΦ env hs hφ.1, hφ.2⟩

/-- Soundness: an expression that the judgment types evaluates, in every environment of the
context of which `Φ` holds, to a value of the type. -/
theorem Typed.sound (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {S : Sig}
    (hS : SigSound O P S) {C : Env → Id → List Value → Prop} {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : Typed O P S C Φ Γ e T) :
    SemTypedIn O P Φ Γ e T := fun env hs hφ =>
  h.soundIn hO hV hT hAd (I := fun _ => True) hS.in (fun _ _ _ _ => trivial) env hs ⟨hφ, trivial⟩

/-- Soundness in every environment of the context. -/
theorem Typed.sound' (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {S : Sig}
    (hS : SigSound O P S) {C : Env → Id → List Value → Prop} {Γ : List (Id × Ty)} {e : Expr}
    {T : Ty} (h : Typed O P S C (fun _ => True) Γ e T) : SemTyped O P Γ e T :=
  fun env hs => h.sound hO hV hT hAd hS env hs trivial

/-- The identity on integers, applied to a literal, is typed. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x : Id} {i : Int}
    (hx : LamAdmissible O P [.Param x .IntegerType] (.Variable x)
      (.PiType [.Param x .IntegerType] .IntegerType)) :
    Typed O P S C Φ [] (.Application (.Lambda [.Param x .IntegerType] (.Variable x))
      [.IntegerLiteral i]) .IntegerType :=
  .app ((Ground.prim .int).notFree x)
    (.lam (.prim .int) (.same (.prim .int)) Prim.int.shapeTyped Prim.int.typedShape
      (.var .head) hx) .int

/-- A higher-order function is typed, and applied to a lambda: `(λf. f 1) (λx. x)`, where the
values of the shape of the functions of integers are functions of integers. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {f x : Id}
    (hF : ShapeTyped O P (.FunctionType [.IntegerType] .IntegerType))
    (hf : LamAdmissible O P [.Param f (.FunctionType [.IntegerType] .IntegerType)]
      (.Application (.Variable f) [.IntegerLiteral 1])
      (.PiType [.Param f (.FunctionType [.IntegerType] .IntegerType)] .IntegerType))
    (hx : LamAdmissible O P [.Param x .IntegerType] (.Variable x)
      (.PiType [.Param x .IntegerType] .IntegerType)) :
    Typed O P S C Φ [] (.Application
      (.Lambda [.Param f (.FunctionType [.IntegerType] .IntegerType)]
        (.Application (.Variable f) [.IntegerLiteral 1]))
      [.Lambda [.Param x .IntegerType] (.Variable x)]) .IntegerType :=
  .app ((Ground.prim .int).notFree f)
    (.lam (.fn (.prim .int) (.prim .int)) (.same (.prim .int)) hF
      Prim.int.typedShape (.appFn (.var .head) .int) hf)
    (.erased (.pi (.prim .int) (.same (.prim .int))) (.lam (.prim .int) (.same (.prim .int))
      Prim.int.shapeTyped Prim.int.typedShape (.var .head) hx))

/-- A lambda of two parameters, applied: `(λ(x: Int, y: Boolean). y)(1, true)`. -/
example {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {x y : Id} (hyx : y ≠ x)
    (hl : LamAdmissible O P [.Param x .IntegerType, .Param y .BooleanType] (.Variable y)
      (.PiType [.Param x .IntegerType, .Param y .BooleanType] .BooleanType)) :
    Typed O P S C Φ [] (.Application
      (.Lambda [.Param x .IntegerType, .Param y .BooleanType] (.Variable y))
      [.IntegerLiteral 1, .BooleanLiteral true]) .BooleanType := by
  have hg : GroundParams [.Param x .IntegerType, .Param y .BooleanType] :=
    .cons (.prim .int) (.cons (.prim .bool) .nil)
  refine .apps hg (fun z _ => (Ground.prim .bool).notFree z)
    (.lams hg (.same (.prim .bool))
      (by simp only [param_types, List.mem_cons, List.not_mem_nil, or_false]
          rintro _ (rfl | rfl)
          · exact Prim.int.shapeTyped
          · exact Prim.bool.shapeTyped) Prim.bool.typedShape
      (.var (.tail hyx ((Ground.prim .bool).notFree x) .head)) hl) rfl ?_
  simp only [param_types, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
    List.not_mem_nil, or_false, Prod.mk.injEq]
  rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
  · exact .int
  · exact .bool

end

end Stainless.Typing
