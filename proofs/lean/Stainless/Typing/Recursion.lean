/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Programs

/-!
# Recursive functions

A group of functions that call each other recursively is total at its signatures `R` when the
judgment types their bodies under `R` (and the signatures `S` of the functions before them),
where each call to a function of the group decreases a measure `m` of the function and its
arguments (`sigSound_rec`): SystemFR's typing of recursive functions, with the termination
measure of Stainless's `decreases`. The judgment's path conditions (`Φ`) are what proves a
call's arguments smaller: the conditions of the `if`s around it, in the environment of the body
(`Root`), whose first bindings are the arguments of the current call (`lastArgs`, `Frame`).
-/

namespace Stainless.Typing
open Stainless.Semantics Stainless.Equivalent

/-- The signatures of `R`, then of `S`. -/
def Sig.union (R S : Sig) : Sig := fun f =>
  match R f with
  | some p => some p
  | none => S f

/-- The values of an environment's first `n` bindings: the arguments of the call whose body it is
the environment of, for a function of `n` parameters. -/
def lastArgs (n : Nat) (env : Env) : List Value :=
  ((env_vars env).drop ((env_vars env).length - n)).map Binding.value

theorem lastArgs_bind {n : Nat} {env : Env} {x : Id} {v : Value}
    (h : n ≤ (env_vars env).length) :
    lastArgs n (env_bind env x v) = lastArgs n env := by
  obtain ⟨tys, vars⟩ := env
  simp only [env_vars] at h
  simp only [lastArgs, env_bind, env_vars, List.length_cons]
  rw [Nat.sub_add_comm h, List.drop_succ_cons]

/-- The environments of a body of a function of `n` parameters, called on `vs`. -/
def Frame (n : Nat) (vs : List Value) (env : Env) : Prop :=
  n ≤ (env_vars env).length ∧ lastArgs n env = vs

theorem prepends_frame (n : Nat) (vs : List Value) : Prepends (Frame n vs) :=
  fun env x v ⟨hl, h⟩ => ⟨by obtain ⟨_, _⟩ := env; simp [env_bind, env_vars] at hl ⊢; omega,
    (lastArgs_bind hl).trans h⟩

theorem frame_root {params : List Id} {vs : List Value} {bs : List Binding}
    (h : bind_all params vs = .Ok bs) (tys : List TypeBinding) :
    Frame params.length vs (.Env tys bs) := by
  obtain ⟨hl, hv⟩ := bind_all_values h
  refine ⟨by simp [env_vars, hl], ?_⟩
  simp [lastArgs, env_vars, hl, hv]

/-- The calls that the body of `f`, a function of `n` parameters, makes from `env` decrease the
measure on the functions of the group `R`. -/
def Decreases (R : Sig) (m : Id → List Value → Nat) (f : Id) (n : Nat) (env : Env) (g : Id)
    (vs : List Value) : Prop :=
  (R g).isSome → m g vs < m f (lastArgs n env)

section
variable {O : Oracle} {P : Program}

theorem EvalsList.unique (hO : O.Sound) {env : Env} {es : List Expr} {vs ws : List Value}
    (hv : EvalsList O P env es vs) (hw : EvalsList O P env es ws) : vs = ws := by
  obtain ⟨n, hn⟩ := hv
  obtain ⟨k, hk⟩ := hw
  have h1 := eval_list_mono hO (Int.le_max_left n k) hn
  have h2 := eval_list_mono hO (Int.le_max_right n k) hk
  rw [h1] at h2
  exact Result.Ok.inj h2

/-- A group of recursive functions is total at its signatures `R`, given those of the functions
`S` before it, when the judgment types each body under them, with calls to the group that
decrease the measure `m`. -/
theorem sigSound_rec (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {R S : Sig}
    (hS : SigSound O P S) (m : Id → List Value → Nat)
    (hR : ∀ f s, R f = some s → ∃ body, Defines P f s.tparams s.params body ∧
      s.params.length = s.types.length ∧ (∀ x ∈ s.params, ∀ A ∈ s.types, NotFree x A) ∧
      Typed O P (R.union S) (Decreases R m f s.params.length)
        (fun env => Root s.tparams s.params env ∧ s.pre env) (s.params.zip s.types) body s.result) :
    SigSound O P (R.union S) := by
  have key : ∀ n f s vs, m f vs = n → R f = some s → ∀ tps tenv,
      ArgsHaveTypes O P (.Env (bind_types s.tparams tps tenv) []) vs s.types →
      (∀ bs, bind_all s.params vs = .Ok bs → s.pre (.Env (bind_types s.tparams tps tenv) bs)) →
      ∃ bs r, bind_all s.params vs = .Ok bs ∧ (∃ fuel, call O.lowA P true fuel f tps tenv vs = .Ok r) ∧
        HasType O P (.Env (bind_types s.tparams tps tenv) bs) r s.result := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro f s vs hm hf tps tenv hv hp
      obtain ⟨body, hdef, hl, hxA, hb⟩ := hR f s hf
      have hS' : SigSoundIn O P (R.union S) (Frame s.params.length vs)
          (Decreases R m f s.params.length) := by
        intro g s' hg
        cases hRg : R g with
        | some p =>
          have hp : p = s' := by simpa [Sig.union, hRg] using hg
          subst hp
          intro env tps' ws hI hC hw hp'
          have hlt := hC (by simp [hRg])
          rw [hI.2, hm] at hlt
          exact ih _ hlt g p ws rfl hRg tps' _ hw hp'
        | none =>
          exact hS.in g s' (by simpa [Sig.union, hRg] using hg)
      obtain ⟨bs, hbs⟩ := bind_all_exists (hl.trans hv.length_eq.symm)
      exact call_of_reduces hO hdef hbs tps tenv
        (hb.soundIn hO hV hT hAd hS' (prepends_frame _ vs) _ (sat_of_bind_all hO hV hbs hxA hv)
          ⟨⟨⟨tps, tenv, vs, bs, hbs, rfl⟩, hp bs hbs⟩, frame_root hbs _⟩)
  intro g s hg
  cases hRg : R g with
  | some p =>
    have hp : p = s := by simpa [Sig.union, hRg] using hg
    subst hp
    obtain ⟨-, -, hl, -⟩ := hR g p hRg
    exact ⟨hl, fun tps tenv vs hv hp => key _ g p vs rfl hRg tps tenv hv hp⟩
  | none => exact hS g s (by simpa [Sig.union, hRg] using hg)

/-- A recursive function is total and typed: `f (x : Boolean) = if x then f(false) else 0`, by
the measure that is 1 on `true` and 0 on `false`. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P) {f x : Id}
    (hdef : Defines P f [] [x] (.IfExpr (.Variable x)
      (.FunctionInvocation f [] [.BooleanLiteral false]) (.IntegerLiteral 0))) :
    SigSound O P ((Sig.empty.extend f (.plain [] [x] [.BooleanType] .IntegerType)).union
      Sig.empty) := by
  let m : Id → List Value → Nat := fun _ vs => match vs with
    | [.BoolV true] => 1
    | _ => 0
  refine sigSound_rec hO hV hT hAd sigSound_empty m fun g s hg => ?_
  by_cases hgf : g = f
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq] at hg
    subst hg
    refine ⟨_, hdef, rfl, by simp [(Ground.prim .bool).notFree x],
      .ite (.var .head) (.callPrim (s := (.plain [] [x] [.BooleanType] .IntegerType))
        (by simp [Sig.union, Sig.extend]) (by simp; exact .bool) .int
        rfl (Typed.single .bool) (fun _ => trivial) ?_) .int⟩
    rintro env - ⟨⟨⟨tps, tenv, vs, bs, hbs, rfl⟩, -⟩, hx⟩ ws hws -
    obtain ⟨v, vs', bs', rfl, rfl, hbs'⟩ := bind_all_cons_inv hbs
    cases vs' <;> simp [bind_all] at hbs'
    subst hbs'
    have hw : v = .BoolV true := by
      simpa [lookup_var] using lookup_of_evals_var hx
    have hws' : ws = [.BoolV false] :=
      EvalsList.unique hO hws (evalsList_cons hO ⟨0, by rw [eval]⟩ evalsList_nil)
    subst hw hws'
    simp [m, lastArgs, env_vars, Binding.value]
  · simp [Sig.extend, hgf, Sig.empty] at hg

theorem select_field_mem : ∀ {fields : List Param} {vs : List Value} {sel : Id} {w : Value},
    select_field fields vs sel = .Ok w → w ∈ vs
  | [], _, _, _, h => by simp [select_field] at h
  | .Param _ _ :: _, [], _, _, h => by simp [select_field] at h
  | .Param f _ :: fs, v :: vs, sel, w, h => by
    simp only [select_field] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (select_field_mem h)

/-- A selected field is a field of the value of the selection's expression. -/
theorem evals_selector_inv (hO : O.Sound) {env : Env} {e : Expr} {sel : Id} {w : Value}
    (h : Evals O P env (.ADTSelector e sel) w) :
    ∃ c tps vs, Evals O P env e (.ADTV c tps vs) ∧ w ∈ vs := by
  obtain ⟨n, hn⟩ := h
  rw [eval] at hn
  split at hn
  · next v hv =>
    split at hn
    · next c tps vs =>
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      dsimp only at hn
      split at hn
      · next k _ =>
        obtain ⟨d, s, fields⟩ := k
        exact ⟨c, tps, vs, ⟨n, hv⟩, select_field_mem hn⟩
      all_goals cases hn
    all_goals cases hn
  all_goals cases hn

/-- A recursive function on lists is total: with `List` a sort of the constructors `Nil` and
`Cons(h: Int, t: List)`, `last(l: List): Int = if (l is Cons) (if (l.t is Cons) last(l.t) else
l.h) else 0`, by the size of the argument's value. The call is on a field of the argument, which
is smaller. -/
example (hO : O.Sound) (hV : RespectsValues O) (hT : Total P)
    {WT : Program → Value → Prop} (hAd : O.Admissible WT P)
    (hcons : Ctor P "Cons" "List" [.Param "h" .IntegerType, .Param "t" (.ADTType "List" [])])
    (hs : SortDef P "List" [] none)
    (hdef : Defines P "last" [] ["l"] (.IfExpr (.IsConstructor (.Variable "l") "Cons")
      (.IfExpr (.IsConstructor (.ADTSelector (.Variable "l") "t") "Cons")
        (.FunctionInvocation "last" [] [.ADTSelector (.Variable "l") "t"])
        (.ADTSelector (.Variable "l") "h"))
      (.IntegerLiteral 0))) :
    SigSound O P
      ((Sig.empty.extend "last" (.plain [] ["l"] [.ADTType "List" []] .IntegerType)).union
        Sig.empty) := by
  let m : Id → List Value → Nat := fun _ vs => match vs with
    | [v] => sizeOf v
    | _ => 0
  have hcl := closed_adt (O := O) hO hV hs
  refine sigSound_rec hO hV hT hAd sigSound_empty m fun g s hg => ?_
  by_cases hgf : g = "last"
  · subst hgf
    simp only [Sig.extend, ↓reduceIte, Option.some.injEq] at hg
    subst hg
    refine ⟨_, hdef, rfl, by simp [notFree_adt],
      .ite (.isCtor (.var .head))
        (.ite (.isCtor (.fieldClosed (.var .head) hs hcons (by simp [field_type]) hcl
            fun _ _ h => h.2))
          (.callClosed (s := (.plain [] ["l"] [.ADTType "List" []] .IntegerType))
            (by simp [Sig.union, Sig.extend]) (by simpa using hcl) Prim.int.closed rfl
            (Typed.single (.fieldClosed (.var .head) hs hcons (by simp [field_type]) hcl
              fun _ _ h => h.1.2)) (fun _ => trivial) ?_)
          (.fieldClosed (.var .head) hs hcons (by simp [field_type]) Prim.int.closed
            fun _ _ h => h.1.2))
        .int⟩
    rintro env - ⟨⟨⟨⟨tps, tenv, vs, bs, hbs, rfl⟩, -⟩, -⟩, -⟩ ws hws
    obtain ⟨lv, vs', bs', rfl, rfl, hbs'⟩ := bind_all_cons_inv hbs
    cases vs' <;> simp [bind_all] at hbs'
    subst hbs'
    obtain ⟨w, ws', rfl, hw, hws'⟩ := evalsList_cons_inv hws
    have : ws' = [] := EvalsList.unique hO hws' evalsList_nil
    subst this
    obtain ⟨c, tps', fvs, hl, hmem⟩ := evals_selector_inv hO hw
    have hlv : lv = .ADTV c tps' fvs := by
      simpa [lookup_var] using lookup_of_evals_var hl
    subst hlv
    have := List.sizeOf_lt_of_mem hmem
    intro _
    simp only [lastArgs, env_vars, List.length_cons, List.length_nil, Nat.sub_self,
      List.drop_zero, List.map_cons, List.map_nil, Binding.value]
    simp only [m, Value.ADTV.sizeOf_spec]
    omega
  · simp [Sig.extend, hgf, Sig.empty] at hg

end

end Stainless.Typing
