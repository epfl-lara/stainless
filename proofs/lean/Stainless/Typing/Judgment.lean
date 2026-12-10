/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Weakening
import Stainless.Typing.Tuples
import Stainless.Typing.Base
import Stainless.Typing.Arrows
import Stainless.Typing.Erasure
import Stainless.Typing.Calls

/-!
# The typing judgment

A typing judgment for a first fragment of Stainless's expressions, and its soundness: an
expression that the judgment types evaluates, in every environment of the context, to a value
of the type (`Typed.sound`). The judgment is SystemFR's, on the rules that hold of the
semantics: variables, literals, `let`, `if`, pairs and their projections, lambdas of one
parameter and their applications, and subsumption, whose side condition is the inclusion of the
types' values. Function types are total, so soundness is stated of programs whose function types
are (`Total`).

A call to a function of the program has the function's signature, from a table of signatures
whose functions are total (`SigSound`, see `Typing/Calls.lean`). `sigSound_extend` proves it of
a function whose body the judgment types under the signatures of the functions before it.

The rule for lambdas takes a parameter of a type of `Ground` (the primitive types and the
types of functions between such types) and a result type of `Erasable`, which may refer to the
parameter and may be a type of functions: curried and higher-order functions are typed (see
`Typing/Arrows.lean`). An application has the result type where it doesn't refer to the
parameter (`app`), or with the parameter read as the argument where the argument is a variable
(`appVar`), as SystemFR's substitution. A function typed by a lambda is one of the erased type
(`erased`), which a parameter of a type of functions takes and `appFn` applies.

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

/-- The typing judgment. -/
inductive Typed (O : Oracle) (P : Program) (S : Sig) : List (Id × Ty) → Expr → Ty → Prop
  | var {Γ x T} : HasVar Γ x T → Typed O P S Γ (.Variable x) T
  | int {Γ i} : Typed O P S Γ (.IntegerLiteral i) .IntegerType
  | bool {Γ b} : Typed O P S Γ (.BooleanLiteral b) .BooleanType
  | unit {Γ} : Typed O P S Γ .UnitLiteral .UnitType
  | let_ {Γ x value body A B} : NotFree x A → NotFree x B → Typed O P S Γ value A →
      Typed O P S ((x, A) :: Γ) body B → Typed O P S Γ (.Let x value body) B
  | ite {Γ c t e T} : Typed O P S Γ c .BooleanType → Typed O P S Γ t T →
      Typed O P S Γ e T →
      Typed O P S Γ (.IfExpr c t e) T
  | pair {Γ a b A B} : Typed O P S Γ a A → Typed O P S Γ b B →
      Typed O P S Γ (.Tuple [a, b]) (.TupleType [A, B])
  | select {Γ e ts} {i : Nat} {T} : Typed O P S Γ e (.TupleType ts) → ts[i]? = some T →
      Typed O P S Γ (.TupleSelect e ((i : Int) + 1)) T
  | lam {Γ x A B body} : Ground A → Erasable B → Typed O P S ((x, A) :: Γ) body B →
      Typed O P S Γ (.Lambda [.Param x A] body) (.PiType [.Param x A] B)
  | app {Γ f a x A B} : NotFree x B → Typed O P S Γ f (.PiType [.Param x A] B) →
      Typed O P S Γ a A → Typed O P S Γ (.Application f [a]) B
  | appVar {Γ f x z A B B'} : Renames x z B B' → Typed O P S Γ f (.PiType [.Param x A] B) →
      Typed O P S Γ (.Variable z) A → Typed O P S Γ (.Application f [.Variable z]) B'
  | appFn {Γ f a A B} : Typed O P S Γ f (.FunctionType [A] B) → Typed O P S Γ a A →
      Typed O P S Γ (.Application f [a]) B
  | erased {Γ e T} : Erasable T → Typed O P S Γ e T → Typed O P S Γ e (erase T)
  | call {Γ f a A B} : S f = some (A, B) → Typed O P S Γ a A →
      Typed O P S Γ (.FunctionInvocation f [] [a]) B
  | sub {Γ e T U} : Typed O P S Γ e T → (∀ env, Sat O P Γ env → Subtype O P env T U) →
      Typed O P S Γ e U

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

/-- Soundness: an expression that the judgment types evaluates, in every environment of the
context, to a value of the type. -/
theorem Typed.sound (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    (hS : SigSound O P S) {Γ : List (Id × Ty)} {e : Expr} {T : Ty} (h : Typed O P S Γ e T) :
    SemTyped O P Γ e T := by
  induction h with
  | var h => exact semTyped_var hO hV h
  | int => exact fun _ _ => reduces_int
  | bool => exact fun _ _ => reduces_bool
  | unit => exact fun _ _ => reduces_unit
  | let_ hA hB _ _ ihv ihb =>
    intro env hs
    refine reduces_let_weak hO hV hB (ihv env hs) fun a _ ha => ?_
    exact ihb _ ⟨env, a, rfl, hs, hasType_bind hO hV hA ha⟩
  | ite _ _ _ ihc iht ihe =>
    intro env hs
    obtain ⟨v, hv, hb⟩ := ihc env hs
    obtain ⟨b, rfl⟩ := hasType_bool.mp hb
    exact reduces_if hO ⟨b, hv⟩ (fun _ => iht env hs) (fun _ => ihe env hs)
  | pair _ _ iha ihb =>
    intro env hs
    obtain ⟨va, ha, hA⟩ := iha env hs
    obtain ⟨vb, hb, hB⟩ := ihb env hs
    exact reduces_tuple (evalsList_cons hO ha (evalsList_cons hO hb evalsList_nil))
      (haveTypes_cons.mpr ⟨hA, haveTypes_cons.mpr ⟨hB, haveTypes_nil⟩⟩)
  | select _ hi ih => exact fun env hs => reduces_select (ih env hs) hi
  | lam hA hB _ ih =>
    exact semTyped_lam hO hV hA (notFree_erase _ _) (fun _ _ => hasType_erase hO hB) ih
  | appVar hr _ _ ihf iha => exact semTyped_app_var hO hV hT hr ihf iha
  | appFn _ _ ihf iha => exact semTyped_app_fn hO hT ihf iha
  | erased hT' _ ih =>
    exact fun env hs => (ih env hs).imp fun _ h => ⟨h.1, hasType_erase hO hT' h.2⟩
  | app hx _ _ ihf iha => exact semTyped_app hO hV hT hx ihf iha
  | call hf _ iha => exact semTyped_call hO hS hf iha
  | sub _ hsub ih => exact fun env hs => reduces_sub (ih env hs) (hsub env hs)

/-- The identity on integers, applied to a literal, is typed. -/
example {S : Sig} {x : Id} {i : Int} :
    Typed O P S [] (.Application (.Lambda [.Param x .IntegerType] (.Variable x))
      [.IntegerLiteral i]) .IntegerType :=
  .app ((Ground.prim .int).notFree x)
    (.lam (.prim .int) (.same (Ground.prim .int).erase) (.var .head)) .int

/-- A curried function is typed: the first projection of two integers. -/
example {S : Sig} {x y : Id} (hxy : x ≠ y) :
    Typed O P S [] (.Lambda [.Param x .IntegerType] (.Lambda [.Param y .IntegerType] (.Variable x)))
      (.PiType [.Param x .IntegerType] (.PiType [.Param y .IntegerType] .IntegerType)) :=
  .lam (.prim .int) (.pi (.prim .int))
    (.lam (.prim .int) (.same (Ground.prim .int).erase)
      (.var (.tail hxy ((Ground.prim .int).notFree y) .head)))

/-- A higher-order function is typed, and applied to a lambda: `(λf. f 1) (λx. x)`. -/
example {S : Sig} {f x : Id} :
    Typed O P S [] (.Application
      (.Lambda [.Param f (.FunctionType [.IntegerType] .IntegerType)]
        (.Application (.Variable f) [.IntegerLiteral 1]))
      [.Lambda [.Param x .IntegerType] (.Variable x)]) .IntegerType :=
  .app ((Ground.prim .int).notFree f)
    (.lam (.fn (.prim .int) (.prim .int)) (.same (Ground.prim .int).erase)
      (.appFn (.var .head) .int))
    (.erased (.pi (.prim .int)) (.lam (.prim .int) (.same (Ground.prim .int).erase) (.var .head)))

/-- A function whose body the judgment types, under the signatures of the functions defined
before it, is total at its signature: the table extended with it is sound. Functions that don't
call each other recursively get their signatures this way, in the order of their definitions. -/
theorem sigSound_extend (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {S : Sig}
    (hS : SigSound O P S) {f x : Id} {body : Expr} {A B : Ty}
    (hdef : Defines P f [] [x] body) (hA : Prim A) (hB : Prim B)
    (hb : Typed O P S [(x, A)] body B) : SigSound O P (S.extend f A B) := by
  intro g A' B' hg
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, if_true, Option.some.injEq, Prod.mk.injEq] at hg
    obtain ⟨rfl, rfl⟩ := hg
    exact ⟨hA, hB, fun tenv v hv =>
      call_of_semTyped hO hdef hA hB (hb.sound hO hV hT hS) tenv hv⟩
  · simp only [Sig.extend, hgf, if_false] at hg
    exact hS g A' B' hg

/-- The identity on integers, defined as a function of the program, is total, and a call to it
is typed. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P) {f x : Id}
    (hdef : Defines P f [] [x] (.Variable x)) :
    SigSound O P (Sig.empty.extend f .IntegerType .IntegerType) ∧
      Typed O P (Sig.empty.extend f .IntegerType .IntegerType) []
        (.FunctionInvocation f [] [.IntegerLiteral 3]) .IntegerType :=
  ⟨sigSound_extend hO hV hT sigSound_empty hdef .int .int (.var .head),
    .call (by simp [Sig.extend]) .int⟩

end

end Stainless.Typing
