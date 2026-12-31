/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Lambdas
import Stainless.Typing.ADTs
import Stainless.Typing.Match

/-!
# Data types in the judgment

The open rules for the values of sorts: a constructor applied to arguments whose values have its
fields' types, where the sort's invariant holds of the value (`semTyped_adt`), the test of
a constructor (`semTyped_isCtor`), and the selection of a field where the test of its
constructor holds (`semTyped_field`), which the condition of an `if` gives its branch. A sort's
type parameters are bound to its type arguments in the fields' types, so the rules hold for
polymorphic sorts.

For monomorphic sorts, the premises on the fields' types hold where these types are ones whose
values don't depend on the environment (`Closed`): the primitive types (`Prim.closed`), and the
monomorphic sorts without invariants (`closed_adt`), so a sort's fields may be of the sort
itself, as a list's tail is. The fields' types then don't refer to the earlier fields, and a
field selected from a value has its type in every environment (`Typed.adtClosed` and
`Typed.fieldClosed`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The values of `T` don't depend on the environment. -/
def Closed (O : Oracle) (P : Program) (T : Ty) : Prop :=
  ∀ env env' v, HasType O P env v T → HasType O P env' v T

section
variable {O : Oracle} {P : Program}

theorem Prim.closed {A : Ty} (h : Prim A) : Closed O P A := fun _ _ _ hv => h.hasType_env hv

theorem sortDef_unique {s : Id} {tparams tparams' : List Id} {inv inv' : Option Id}
    (h : SortDef P s tparams inv) (h' : SortDef P s tparams' inv') :
    tparams = tparams' ∧ inv = inv' := by
  obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
  obtain ⟨t, e, hs⟩ := h
  obtain ⟨t', e', hs'⟩ := h'
  rw [hs] at hs'
  cases hs'
  exact ⟨rfl, rfl⟩

/-- The values of a monomorphic sort without an invariant don't depend on the environment. -/
theorem closed_adt (hO : O.Sound) (hV : Equivalent.RespectsValues O) {s : Id}
    (hs : SortDef P s [] none) :
    Closed O P (.ADTType s []) := by
  intro env env' v h
  obtain ⟨c, vs, fields, tparams, inv, rfl, hc, hs', hps, -⟩ := (hasType_adt hO hV).mp h
  obtain ⟨rfl, rfl⟩ := sortDef_unique hs' hs
  refine (hasType_adt hO hV).mpr ⟨c, vs, fields, [], none, ?_, hc, hs, ?_, fun f hf => by cases hf⟩
  · rw [resolve_nil hO, resolve_nil hO]
  · simpa [bind_types] using hps

/-- Values of closed types have the types of parameters of these types. -/
theorem paramsHaveTypes_closed (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    ∀ {fields : List Param} {env env' : Env} {vs : List Value},
    (∀ A ∈ param_types fields, Closed O P A) → ArgsHaveTypes O P env vs (param_types fields) →
      ParamsHaveTypes O P env' vs fields
  | [], _, _, _, _, h => by cases h; exact paramsHaveTypes_nil
  | .Param x A :: fields, env, env', _, hcl, h => by
    simp only [param_types] at h hcl
    cases h with
    | cons hv hvs =>
      exact (paramsHaveTypes_cons hO hV).mpr ⟨hcl A List.mem_cons_self _ _ _ hv,
        paramsHaveTypes_closed hO hV (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) hvs⟩

/-- ADT introduction under a context, for a sort with type parameters: the arguments' types give
the values of the fields' types where the sort's type parameters are bound to the type
arguments, and the sort's invariant, if any, holds of the constructed value. -/
theorem semTyped_adt (hO : O.Sound) (hV : Equivalent.RespectsValues O) {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {c s : Id}
    {fields : List Param} {tparams : List Id} {inv : Option Id} {targs As' : List Ty}
    {args : List Expr}
    (hc : Ctor P c s fields) (hs : SortDef P s tparams inv) (hl : args.length = As'.length)
    (ha : ∀ a A, (a, A) ∈ args.zip As' → SemTypedIn O P Φ Γ a A)
    (hf : ∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
      ParamsHaveTypes O P (.Env (bind_types tparams targs (env_types env)) []) vs fields)
    (hinv : ∀ env, Sat O P Γ env → Φ env → ∀ vs, EvalsList O P env args vs →
      ArgsHaveTypes O P env vs As' → ∀ f, inv = some f →
        InvariantHolds O P f targs (env_types env) (adtValue O env c targs vs)) :
    SemTypedIn O P Φ Γ (.ADT c targs args) (.ADTType s targs) := by
  intro env hs' hφ
  obtain ⟨vs, hvs, hts⟩ := reduces_args hO hl fun a A h => ha a A h env hs' hφ
  exact reduces_adt hO hV hvs hc hs (hf env hs' hφ vs hts) (hinv env hs' hφ vs hvs hts)

/-- ADT elimination under a context, for a sort with type parameters: the selection of a field
of a constructor, where the test of the constructor holds, has a type `T'` that the field's
type gives where the sort's type parameters are bound to the type arguments. -/
theorem semTyped_field (hO : O.Sound) (hV : Equivalent.RespectsValues O) {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {e : Expr}
    {c s s' sel : Id} {tparams : List Id} {targs : List Ty} {inv : Option Id}
    {fields : List Param} {t T' : Ty}
    (he : SemTypedIn O P Φ Γ e (.ADTType s targs)) (hs : SortDef P s tparams inv)
    (hc : Ctor P c s' fields) (hsel : field_type fields sel = some t)
    (hT : ∀ env, Sat O P Γ env → Φ env → ∀ vs w,
      HasType O P (field_env (.Env (bind_types tparams targs (env_types env)) []) fields vs sel)
        w t → HasType O P env w T')
    (hk : ∀ env, Sat O P Γ env → Φ env → Evals O P env (.IsConstructor e c) (.BoolV true)) :
    SemTypedIn O P Φ Γ (.ADTSelector e sel) T' := by
  intro env hs' hφ
  obtain ⟨v, hv, ht⟩ := he env hs' hφ
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := (hasType_adt hO hV).mp ht
  have hcd := Evals.unique hO (hk env hs' hφ) (evals_isConstructor hv)
  have hcd' : c = d := of_decide_eq_true (Value.BoolV.inj hcd).symm
  subst hcd'
  obtain ⟨w, hw, hwt⟩ := reduces_selector hO hV hv ht hc hs hsel
  exact ⟨w, hw, hT env hs' hφ vs w hwt⟩

/-- The test of a constructor, under a context. -/
theorem semTyped_isCtor (hO : O.Sound) (hV : Equivalent.RespectsValues O) {Φ : Env → Prop}
    {Γ : List (Id × Ty)} {e : Expr} {c s : Id}
    {args : List Ty} (he : SemTypedIn O P Φ Γ e (.ADTType s args)) :
    SemTypedIn O P Φ Γ (.IsConstructor e c) .BooleanType := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := he env hs hφ
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := (hasType_adt hO hV).mp ht
  exact ⟨_, evals_isConstructor hv, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- The pattern of the constructor `c` that binds its fields to `xs`. -/
def ctorPattern (c : Id) (xs : List Id) : Pattern :=
  .ADTPattern none c (xs.map fun x => .WildcardPattern (some x))

/-- The case of the constructor `c` that binds its fields to `xs` (of the types `As`, which the
case doesn't use) and returns `rhs`. -/
def ctorCase (k : Id × List Id × List Ty × Expr) : MatchCase :=
  .MatchCase (ctorPattern k.1 k.2.1) none k.2.2.2

/-- What is known of the environments of a case's right-hand side: they bind the fields of the
value of the scrutinee `e`, a value of the constructor `c`, to `xs`, in an environment of which
`Φ` holds. -/
def BindCase (Φ : Env → Prop) (O : Oracle) (P : Program) (e : Expr) (c : Id) (xs : List Id)
    (env : Env) : Prop :=
  ∃ tys vars tps vs bs, env = .Env tys (append_env bs vars) ∧ Φ (.Env tys vars) ∧
    Evals O P (.Env tys vars) e (.ADTV c tps vs) ∧ bind_all xs vs = .Ok bs

theorem ctor_unique {c s s' : Id} {fs fs' : List Param} (h : Ctor P c s fs)
    (h' : Ctor P c s' fs') : s = s' ∧ fs = fs' := by
  obtain ⟨_, cs, _, _, _, _⟩ := P
  obtain ⟨d, h⟩ := h
  obtain ⟨d', h'⟩ := h'
  rw [h] at h'
  cases h'
  exact ⟨rfl, rfl⟩

theorem matchesAll_vars (hO : O.Sound) {env : Env} : ∀ {xs : List Id} {vs : List Value}
    {bs : List Binding}, bind_all xs vs = .Ok bs →
      MatchesAll O P env vs (xs.map fun x => .WildcardPattern (some x)) (some bs)
  | [], vs, bs, h => by
    cases vs <;> simp [bind_all] at h
    subst h; exact matchesAll_nil
  | x :: xs, _, _, h => by
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    exact matchesAll_cons hO matches_wildcard (matchesAll_vars hO hbs)

theorem matches_ctor (hO : O.Sound) {env : Env} {c : Id} {tps : List Ty} {xs : List Id}
    {vs : List Value} {bs : List Binding} (h : bind_all xs vs = .Ok bs) :
    Matches O P env (.ADTV c tps vs) (ctorPattern c xs) (some bs) :=
  matches_adt (matchesAll_vars hO h)

/-- Values of the types of parameters of closed types have these types in every environment. -/
theorem argsHaveTypes_of_params (hO : O.Sound) (hV : Equivalent.RespectsValues O) :
    ∀ {fields : List Param} {env env' : Env} {vs : List Value},
    (∀ A ∈ param_types fields, Closed O P A) → ParamsHaveTypes O P env vs fields →
      ArgsHaveTypes O P env' vs (param_types fields)
  | [], _, _, [], _, _ => .nil
  | [], _, _, _ :: _, _, h => by
    obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs h
    simp [Oracle.rhsWith] at hqa
  | .Param _ _ :: _, _, _, [], _, h => by
    obtain ⟨qa, -, hqa⟩ := Oracle.DetA.exists_rhs h
    simp [Oracle.rhsWith] at hqa
  | .Param x A :: fields, env, env', v :: vs, hcl, h => by
    obtain ⟨h1, h2⟩ := (paramsHaveTypes_cons hO hV).mp h
    simp only [param_types] at hcl ⊢
    exact .cons (hcl A List.mem_cons_self _ _ _ h1)
      (argsHaveTypes_of_params hO hV (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) h2)

/-- The environment that binds variables to values of types that don't refer to them, in an
environment of `Γ`, is one of the context of the variables and `Γ`. -/
theorem sat_append_vars (hO : O.Sound) (hV : RespectsValues O) {Γ : List (Id × Ty)}
    {tys : List TypeBinding} {vars : List Binding} (hs : Sat O P Γ (.Env tys vars)) :
    ∀ {xs : List Id} {vs : List Value} {bs : List Binding} {As : List Ty},
      bind_all xs vs = .Ok bs → (∀ A ∈ As, ∀ x ∈ xs, NotFree x A) →
      ArgsHaveTypes O P (.Env tys vars) vs As →
      Sat O P (xs.zip As ++ Γ) (.Env tys (append_env bs vars))
  | [], vs, bs, As, h, _, hv => by
    cases vs <;> simp [bind_all] at h
    subst h
    cases hv
    simpa [append_env] using hs
  | x :: xs, _, _, A :: As, h, hx, hv => by
    have hm' := bind_all_mem h
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    cases hv with
    | cons hA hrest =>
      exact ⟨.Env tys (append_env bs' vars), v, rfl,
        sat_append_vars hO hV hs hbs
          (fun B hB y hy => hx B (List.mem_cons_of_mem _ hB) y (List.mem_cons_of_mem _ hy)) hrest,
        (hasType_append hO hV fun y w hm => hx A List.mem_cons_self y (hm' y w hm)).mpr hA⟩
  | _ :: _, _, _, [], h, _, hv => by
    cases hv
    simp [bind_all] at h

/-- Pattern matching under a context, on a value of a sort, by cases of its constructors whose
patterns bind the fields to variables. Each case gives the types `As` of its variables, which
the values of the constructor's fields have where the sort's type parameters are bound to its
type arguments. The cases are exhaustive, and each right-hand side is typed where its
constructor's fields are bound, of which `Ψ` holds; the result type and the variables' types
don't refer to the variables. -/
theorem semTyped_match (hO : O.Sound) (hV : RespectsValues O) {Φ : Env → Prop}
    {Ψ : Id → List Id → Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {s : Id}
    {tparams : List Id} {targs : List Ty} {inv : Option Id}
    {cs : List (Id × List Id × List Ty × Expr)} {T : Ty}
    (he : SemTypedIn O P Φ Γ e (.ADTType s targs)) (hs : SortDef P s tparams inv)
    (hctor : ∀ c xs As rhs, (c, xs, As, rhs) ∈ cs → (∀ x ∈ xs, NotFree x T) ∧
      (∀ A ∈ As, ∀ x ∈ xs, NotFree x A) ∧ xs.length = As.length ∧
        ∀ fs, Ctor P c s fs → ∀ env, Sat O P Γ env → Φ env → ∀ vs,
          ParamsHaveTypes O P (.Env (bind_types tparams targs (env_types env)) []) vs fs →
          ArgsHaveTypes O P env vs As)
    (hrhs : ∀ c xs As rhs, (c, xs, As, rhs) ∈ cs →
      SemTypedIn O P (Ψ c xs) (xs.zip As ++ Γ) rhs T)
    (hΨ : ∀ c xs tys vars tps vs bs, Φ (.Env tys vars) →
      Evals O P (.Env tys vars) e (.ADTV c tps vs) → bind_all xs vs = .Ok bs →
      Ψ c xs (.Env tys (append_env bs vars)))
    (hexh : ∀ c fs, Ctor P c s fs → ∃ xs As rhs, (c, xs, As, rhs) ∈ cs) :
    SemTypedIn O P Φ Γ (.MatchExpr e (cs.map ctorCase)) T := by
  intro env hsat hφ
  obtain ⟨tys, vars⟩ := env
  obtain ⟨v, hv, ht⟩ := he _ hsat hφ
  obtain ⟨d, vs, fd, tparams', inv', rfl, hcd, hsd, hps, -⟩ := (hasType_adt hO hV).mp ht
  obtain ⟨rfl, -⟩ := sortDef_unique hsd hs
  have key : ∀ cs' : List (Id × List Id × List Ty × Expr), (∀ k ∈ cs', k ∈ cs) →
      (∃ xs As rhs, (d, xs, As, rhs) ∈ cs') →
      ∃ r, CasesEval O P (.Env tys vars)
        (.ADTV d (erase_all (O.resolve_all (env_types (.Env tys vars)) targs)) vs)
        (cs'.map ctorCase) r ∧ HasType O P (.Env tys vars) r T := by
    intro cs'
    induction cs' with
    | nil => rintro - ⟨_, _, _, h⟩; cases h
    | cons k rest ih =>
      obtain ⟨c, xs, As, rhs⟩ := k
      intro hsub hex
      by_cases hc : c = d
      · subst hc
        have hmem := hsub _ List.mem_cons_self
        obtain ⟨hx, hxA, hl, hf⟩ := hctor c xs As rhs hmem
        have hargs := hf fd hcd _ hsat hφ vs hps
        obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans hargs.length_eq.symm)
        obtain ⟨r, hr, hrt⟩ := hrhs c xs As rhs hmem _ (sat_append_vars hO hV hsat hbs hxA hargs)
          (hΨ c xs tys vars _ vs bs hφ hv hbs)
        exact ⟨r, casesEval_hit hO (matches_ctor hO hbs) hr,
          (hasType_append hO hV fun y _ hm => hx y (bind_all_mem hbs y _ hm)).mp hrt⟩
      · obtain ⟨r, hr, hrt⟩ := ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) (by
          obtain ⟨xs', As', rhs', h⟩ := hex
          rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd rfl hc
          · exact ⟨xs', As', rhs', h⟩)
        exact ⟨r, casesEval_miss hO (matches_adt_ne hc) hr, hrt⟩
  obtain ⟨xs, As, rhs, hm⟩ := hexh d fd hcd
  obtain ⟨r, hr, hrt⟩ := key cs (fun _ h => h) ⟨xs, As, rhs, hm⟩
  exact reduces_match hO hv hr hrt

end

end Stainless.Typing
