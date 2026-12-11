/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Lambdas
import Stainless.Typing.ADTs
import Stainless.Typing.Match

/-!
# Data types in the judgment

The open rules for the values of sorts: a constructor of a sort without an invariant applied to
arguments whose values have its fields' types (`semTyped_adt`), the test of a constructor
(`semTyped_isCtor`), and the selection of a field where the test of its constructor holds
(`semTyped_field`), which the condition of an `if` gives its branch. A sort's type parameters
are bound to its type arguments in the fields' types, so the rules hold for polymorphic sorts.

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
theorem closed_adt (hO : O.Sound) {s : Id} (hs : SortDef P s [] none) :
    Closed O P (.ADTType s []) := by
  intro env env' v h
  obtain ⟨c, vs, fields, tparams, inv, rfl, hc, hs', hps, -⟩ := hasType_adt.mp h
  obtain ⟨rfl, rfl⟩ := sortDef_unique hs' hs
  refine hasType_adt.mpr ⟨c, vs, fields, [], none, ?_, hc, hs, ?_, fun f hf => by cases hf⟩
  · rw [resolve_nil hO, resolve_nil hO]
  · simpa [bind_types] using hps

/-- Values of closed types have the types of parameters of these types. -/
theorem paramsHaveTypes_closed : ∀ {fields : List Param} {env env' : Env} {vs : List Value},
    (∀ A ∈ param_types fields, Closed O P A) → ArgsHaveTypes O P env vs (param_types fields) →
      ParamsHaveTypes O P env' vs fields
  | [], _, _, _, _, h => by cases h; exact paramsHaveTypes_nil
  | .Param x A :: fields, env, env', _, hcl, h => by
    simp only [param_types] at h hcl
    cases h with
    | cons hv hvs =>
      exact paramsHaveTypes_cons.mpr ⟨hcl A List.mem_cons_self _ _ _ hv,
        paramsHaveTypes_closed (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) hvs⟩

/-- ADT introduction under a context, for a sort with type parameters and without an invariant:
the arguments' types give the values of the fields' types where the sort's type parameters are
bound to the type arguments. -/
theorem semTyped_adt (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {c s : Id}
    {fields : List Param} {tparams : List Id} {targs As' : List Ty} {args : List Expr}
    (hc : Ctor P c s fields) (hs : SortDef P s tparams none) (hl : args.length = As'.length)
    (ha : ∀ a A, (a, A) ∈ args.zip As' → SemTypedIn O P Φ Γ a A)
    (hf : ∀ env, Sat O P Γ env → Φ env → ∀ vs, ArgsHaveTypes O P env vs As' →
      ParamsHaveTypes O P (.Env (bind_types tparams targs (env_types env)) []) vs fields) :
    SemTypedIn O P Φ Γ (.ADT c targs args) (.ADTType s targs) := by
  intro env hs' hφ
  obtain ⟨vs, hvs, hts⟩ := reduces_args hO hl fun a A h => ha a A h env hs' hφ
  exact reduces_adt hO hvs hc hs (hf env hs' hφ vs hts) fun f hf => by cases hf

/-- ADT elimination under a context, for a sort with type parameters: the selection of a field
of a constructor, where the test of the constructor holds, has a type `T'` that the field's
type gives where the sort's type parameters are bound to the type arguments. -/
theorem semTyped_field (hO : O.Sound) {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr}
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
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := hasType_adt.mp ht
  have hcd := Evals.unique hO (hk env hs' hφ) (evals_isConstructor hv)
  have hcd' : c = d := of_decide_eq_true (Value.BoolV.inj hcd).symm
  subst hcd'
  obtain ⟨w, hw, hwt⟩ := reduces_selector hv ht hc hs hsel
  exact ⟨w, hw, hT env hs' hφ vs w hwt⟩

/-- The test of a constructor, under a context. -/
theorem semTyped_isCtor {Φ : Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {c s : Id}
    {args : List Ty} (he : SemTypedIn O P Φ Γ e (.ADTType s args)) :
    SemTypedIn O P Φ Γ (.IsConstructor e c) .BooleanType := by
  intro env hs hφ
  obtain ⟨v, hv, ht⟩ := he env hs hφ
  obtain ⟨d, vs, -, -, -, rfl, -⟩ := hasType_adt.mp ht
  exact ⟨_, evals_isConstructor hv, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- The pattern of the constructor `c` that binds its fields to `xs`. -/
def ctorPattern (c : Id) (xs : List Id) : Pattern :=
  .ADTPattern none c (xs.map fun x => .WildcardPattern (some x))

/-- The case of the constructor `c` that binds its fields to `xs` (its fields are `fs`, which the
case doesn't use) and returns `rhs`. -/
def ctorCase (k : Id × List Id × List Param × Expr) : MatchCase :=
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
theorem argsHaveTypes_of_params : ∀ {fields : List Param} {env env' : Env} {vs : List Value},
    (∀ A ∈ param_types fields, Closed O P A) → ParamsHaveTypes O P env vs fields →
      ArgsHaveTypes O P env' vs (param_types fields)
  | [], _, _, [], _, _ => .nil
  | [], _, _, _ :: _, _, h => by
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp [Oracle.rhsWith] at this
  | .Param _ _ :: _, _, _, [], _, h => by
    have := h.rhs (Oracle.consistent_fill fun _ => false)
    simp [Oracle.rhsWith] at this
  | .Param x A :: fields, env, env', v :: vs, hcl, h => by
    obtain ⟨h1, h2⟩ := paramsHaveTypes_cons.mp h
    simp only [param_types] at hcl ⊢
    exact .cons (hcl A List.mem_cons_self _ _ _ h1)
      (argsHaveTypes_of_params (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) h2)

/-- The environment that binds variables to values of closed types, in an environment of `Γ`,
is one of the context of the variables and `Γ`. -/
theorem sat_append_closed {Γ : List (Id × Ty)} {tys : List TypeBinding} {vars : List Binding}
    (hs : Sat O P Γ (.Env tys vars)) : ∀ {xs : List Id} {vs : List Value} {bs : List Binding}
      {As : List Ty}, bind_all xs vs = .Ok bs → (∀ A ∈ As, Closed O P A) →
      ArgsHaveTypes O P (.Env [] []) vs As →
      Sat O P (xs.zip As ++ Γ) (.Env tys (append_env bs vars))
  | [], vs, bs, As, h, _, hv => by
    cases vs <;> simp [bind_all] at h
    subst h
    cases hv
    simpa [append_env] using hs
  | x :: xs, _, _, _, h, hcl, hv => by
    obtain ⟨v, vs', bs', rfl, rfl, hbs⟩ := bind_all_cons_inv h
    cases hv with
    | cons hA hrest =>
      exact ⟨.Env tys (append_env bs' vars), v, rfl,
        sat_append_closed hs hbs (fun B hB => hcl B (List.mem_cons_of_mem _ hB)) hrest,
        hcl _ List.mem_cons_self _ _ _ hA⟩

/-- Pattern matching under a context, on a value of a monomorphic sort, by cases of its
constructors whose patterns bind the fields to variables. The cases are exhaustive, and each
right-hand side is typed where its constructor's fields are bound, of which `Ψ` holds; the result
type doesn't refer to the variables. -/
theorem semTyped_match (hO : O.Sound) (hV : RespectsValues O) {Φ : Env → Prop}
    {Ψ : Id → List Id → Env → Prop} {Γ : List (Id × Ty)} {e : Expr} {s : Id}
    {inv : Option Id} {cs : List (Id × List Id × List Param × Expr)} {T : Ty}
    (he : SemTypedIn O P Φ Γ e (.ADTType s [])) (hs : SortDef P s [] inv)
    (hctor : ∀ c xs fs rhs, (c, xs, fs, rhs) ∈ cs → Ctor P c s fs ∧ xs.length = fs.length ∧
      (∀ A ∈ param_types fs, Closed O P A) ∧ (∀ x ∈ xs, NotFree x T))
    (hrhs : ∀ c xs fs rhs, (c, xs, fs, rhs) ∈ cs →
      SemTypedIn O P (Ψ c xs) (xs.zip (param_types fs) ++ Γ) rhs T)
    (hΨ : ∀ c xs tys vars tps vs bs, Φ (.Env tys vars) →
      Evals O P (.Env tys vars) e (.ADTV c tps vs) → bind_all xs vs = .Ok bs →
      Ψ c xs (.Env tys (append_env bs vars)))
    (hexh : ∀ c fs, Ctor P c s fs → ∃ xs fs' rhs, (c, xs, fs', rhs) ∈ cs) :
    SemTypedIn O P Φ Γ (.MatchExpr e (cs.map ctorCase)) T := by
  intro env hsat hφ
  obtain ⟨tys, vars⟩ := env
  obtain ⟨v, hv, ht⟩ := he _ hsat hφ
  obtain ⟨d, vs, fd, tparams, inv', rfl, hcd, hsd, hps, -⟩ := hasType_adt.mp ht
  obtain ⟨rfl, -⟩ := sortDef_unique hsd hs
  have key : ∀ cs' : List (Id × List Id × List Param × Expr), (∀ k ∈ cs', k ∈ cs) →
      (∃ xs fs rhs, (d, xs, fs, rhs) ∈ cs') →
      ∃ r, CasesEval O P (.Env tys vars) (.ADTV d (erase_all (O.resolve_all tys [])) vs)
        (cs'.map ctorCase) r ∧ HasType O P (.Env tys vars) r T := by
    intro cs'
    induction cs' with
    | nil => rintro - ⟨_, _, _, h⟩; cases h
    | cons k rest ih =>
      obtain ⟨c, xs, fs, rhs⟩ := k
      intro hsub hex
      by_cases hc : c = d
      · subst hc
        have hmem := hsub _ List.mem_cons_self
        obtain ⟨hcf, hl, hcl, hx⟩ := hctor c xs fs rhs hmem
        obtain ⟨-, rfl⟩ := ctor_unique hcf hcd
        have hargs : ArgsHaveTypes O P (.Env [] []) vs (param_types fs) :=
          argsHaveTypes_of_params hcl hps
        obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans
          ((param_types_length fs).symm.trans hargs.length_eq.symm))
        obtain ⟨r, hr, hrt⟩ := hrhs c xs fs rhs hmem _ (sat_append_closed hsat hbs hcl hargs)
          (hΨ c xs tys vars _ vs bs hφ hv hbs)
        exact ⟨r, casesEval_hit hO (matches_ctor hO hbs) hr,
          (hasType_append hO hV fun y _ hm => hx y (bind_all_mem hbs y _ hm)).mp hrt⟩
      · obtain ⟨r, hr, hrt⟩ := ih (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) (by
          obtain ⟨xs', fs', rhs', h⟩ := hex
          rcases List.mem_cons.mp h with h | h
          · cases h; exact absurd rfl hc
          · exact ⟨xs', fs', rhs', h⟩)
        exact ⟨r, casesEval_miss hO (matches_adt_ne hc) hr, hrt⟩
  obtain ⟨xs, fs', rhs, hm⟩ := hexh d fd hcd
  obtain ⟨r, hr, hrt⟩ := key cs (fun _ h => h) ⟨xs, fs', rhs, hm⟩
  exact reduces_match hO hv hr hrt

end

end Stainless.Typing
