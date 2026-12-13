/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Instance.Rules
import Stainless.Equivalent
import Stainless.Local

/-!
# The same up to type instantiation: values

Two values are the same up to type instantiation (`EVT`) when they are the same apart from the
closures and the propositions in them, whose lambdas and terms are the same up to type
instantiation in their type environments, and whose environments give such values to the
variables in scope (`VRT`). The type that a set, a bag or a map carries is the resolved one of
its elements, which nothing reads, so the relation leaves it free. A value is the same as itself
(`EVT.refl`).
-/

namespace Stainless.Instance
open Stainless.Semantics Stainless.Equivalent

mutual
inductive EVT : Value → Value → Prop
  | scalar {v} : scalar v = true → EVT v v
  | tuple {vs ws} : EVTs vs ws → EVT (.TupleV vs) (.TupleV ws)
  | closure {S ps qs b c tys₁ tys₂ vars₁ vars₂ w₁ w₂} : PRs S tys₁ ps tys₂ qs →
      ER (S.binds (param_ids ps)) tys₁ b tys₂ c →
      (∀ x, S x → VL (lookup_var w₁ x) (lookup_var w₂ x)) →
      Local.Agree (.Lambda ps b) vars₁ w₁ → Local.Agree (.Lambda qs c) vars₂ w₂ →
      EVT (.ClosureV ps b (.Env tys₁ vars₁)) (.ClosureV qs c (.Env tys₂ vars₂))
  | prop {S t u tys₁ tys₂ vars₁ vars₂ w₁ w₂} : ER S tys₁ t tys₂ u →
      (∀ x, S x → VL (lookup_var w₁ x) (lookup_var w₂ x)) →
      Local.Agree t vars₁ w₁ → Local.Agree u vars₂ w₂ →
      EVT (.PropV t (.Env tys₁ vars₁)) (.PropV u (.Env tys₂ vars₂))
  | set {t u xs ys} : EVTs xs ys → erase t = erase u → EVT (.SetV t xs) (.SetV u ys)
  | bag {t u xs ys} : EBT xs ys → erase t = erase u → EVT (.BagV t xs) (.BagV u ys)
  | map {k l t u xs ys d e} : EMT xs ys → EVT d e → erase k = erase l → erase t = erase u →
      EVT (.MapV k t xs d) (.MapV l u ys e)
  | adt {c tps vs ws} : EVTs vs ws → EVT (.ADTV c tps vs) (.ADTV c tps ws)
  | array {vs ws} : EVTs vs ws → EVT (.ArrayV vs) (.ArrayV ws)

inductive EVTs : List Value → List Value → Prop
  | nil : EVTs [] []
  | cons {v w vs ws} : EVT v w → EVTs vs ws → EVTs (v :: vs) (w :: ws)

inductive EBT : List BagEntry → List BagEntry → Prop
  | nil : EBT [] []
  | cons {v w n xs ys} : EVT v w → EBT xs ys → EBT (.BagEntry v n :: xs) (.BagEntry w n :: ys)

inductive EMT : List MapEntry → List MapEntry → Prop
  | nil : EMT [] []
  | cons {k l v w xs ys} : EVT k l → EVT v w → EMT xs ys →
      EMT (.MapEntry k v :: xs) (.MapEntry l w :: ys)

/-- Two lookups of a variable both find values that are the same up to type instantiation, or
neither finds one. -/
inductive VL : Result Value → Result Value → Prop
  | ok {a b} : EVT a b → VL (.Ok a) (.Ok b)
  | stuck : VL .Stuck .Stuck
end

/-- The environments give values that are the same up to type instantiation to the variables in
scope, or bind neither. -/
def VRT (S : Scope) (vars₁ vars₂ : List Binding) : Prop :=
  ∀ x, S x → VL (lookup_var vars₁ x) (lookup_var vars₂ x)

/-- The environments of a closure or a proposition give its free variables the values that
environments with values that are the same up to type instantiation give them. -/
def CRT (S : Scope) (e₁ e₂ : Expr) (vars₁ vars₂ : List Binding) : Prop :=
  ∃ w₁ w₂, VRT S w₁ w₂ ∧ Local.Agree e₁ vars₁ w₁ ∧ Local.Agree e₂ vars₂ w₂

theorem VRT.crt {S : Scope} {v1 v2 : List Binding} (h : VRT S v1 v2) (e₁ e₂ : Expr) :
    CRT S e₁ e₂ v1 v2 := ⟨v1, v2, h, Local.Agree.refl _ _, Local.Agree.refl _ _⟩

/-- What two terms capture of environments with values that are the same up to type instantiation. -/
theorem VRT.capture {S : Scope} {v1 v2 : List Binding} (h : VRT S v1 v2) (e₁ e₂ : Expr)
    (tys₁ tys₂ : List TypeBinding) :
    CRT S e₁ e₂ (env_vars (capture (.Env tys₁ v1) e₁)) (env_vars (capture (.Env tys₂ v2) e₂)) :=
  ⟨v1, v2, h, Local.agree_capture e₁ tys₁ v1, Local.agree_capture e₂ tys₂ v2⟩

theorem VRT.nil (S : Scope) : VRT S [] [] := fun _ _ => by simp only [lookup_var]; exact .stuck

theorem VRT.mono {S S' : Scope} {v1 v2 : List Binding} (h : VRT S v1 v2)
    (hs : ∀ x, S' x → S x) : VRT S' v1 v2 := fun x hx => h x (hs x hx)

theorem VRT.none (v1 v2 : List Binding) : VRT Scope.none v1 v2 := fun _ h => h.elim

theorem VRT.bind {S : Scope} {v1 v2 : List Binding} (h : VRT S v1 v2) (x : Id) {a b : Value}
    (hv : EVT a b) : VRT (S.bind x) (.Binding x a :: v1) (.Binding x b :: v2) := by
  intro y hy
  simp only [lookup_var]
  split
  · exact .ok hv
  · rcases hy with hy | hy
    · contradiction
    · exact h y hy

theorem EVTs.length : ∀ {vs ws : List Value}, EVTs vs ws → vs.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ h => by simp [h.length]

/-- Binding the same variables to values that are the same up to type instantiation. -/
theorem VRT.binds {S : Scope} {v1 v2 : List Binding} (h : VRT S v1 v2) :
    ∀ (ids : List Id) {vs ws : List Value} {bs bs' : List Binding}, EVTs vs ws →
      bind_all ids vs = .Ok bs → bind_all ids ws = .Ok bs' →
      VRT (S.binds ids) (append_env bs v1) (append_env bs' v2)
  | [], [], [], _, _, _, h1, h2 => by
    simp only [bind_all] at h1 h2
    cases h1; cases h2
    simp only [append_env]
    exact h.mono fun x hx => hx.resolve_left (by simp)
  | [], _ :: _, _, _, _, _, h1, _ => by simp [bind_all] at h1
  | _ :: _, [], _, _, _, _, h1, _ => by simp [bind_all] at h1
  | x :: ids, v :: vs, w :: ws, bs, bs', .cons hv hvs, h1, h2 => by
    simp only [bind_all] at h1 h2
    cases hc : bind_all ids vs <;> rw [hc] at h1 <;> try (cases h1; done)
    cases hd : bind_all ids ws <;> rw [hd] at h2 <;> try (cases h2; done)
    cases h1; cases h2
    simp only [append_env]
    exact ((VRT.binds h ids hvs hc hd).bind x hv).mono fun y hy => by
      rcases hy with hy | hy
      · rcases List.mem_cons.1 hy with rfl | hy
        · exact .inl rfl
        · exact .inr (.inl hy)
      · exact .inr (.inr hy)

/-! ## A value is the same as itself -/

theorem lookup_type_size : ∀ {tys : List TypeBinding} {x : Id} {b : TypeBinding},
    lookup_type tys x = some b → sizeOf b < sizeOf tys
  | [], _, _, h => by simp [lookup_type] at h
  | .TypeBinding y u uenv :: tys, x, b, h => by
    simp only [lookup_type] at h
    split at h
    · cases h; simp; omega
    · have := lookup_type_size h; simp; omega

/-- A type environment binds its type parameters to types that are the same as themselves. -/
theorem ter_refl_k : ∀ (n : Nat) (tys : List TypeBinding), sizeOf tys < n → TER tys tys
  | 0, _, h => by omega
  | n + 1, tys, h => by
    intro x
    cases hl : lookup_type tys x with
    | none => trivial
    | some b =>
      obtain ⟨a, u, uenv⟩ := b
      have := lookup_type_size hl
      simp only [TypeBinding.TypeBinding.sizeOf_spec] at this
      exact tr_refl (ter_refl_k n uenv (by omega)) u fun _ => trivial

theorem ter_refl (tys : List TypeBinding) : TER tys tys := ter_refl_k _ tys (Nat.lt_succ_self _)

theorem evts_refl : ∀ vs : List Value, (∀ v ∈ vs, EVT v v) → EVTs vs vs
  | [], _ => .nil
  | v :: vs, h => .cons (h v List.mem_cons_self)
      (evts_refl vs fun a ha => h a (List.mem_cons_of_mem _ ha))

theorem ebt_refl : ∀ xs : List BagEntry, (∀ v n, BagEntry.BagEntry v n ∈ xs → EVT v v) → EBT xs xs
  | [], _ => .nil
  | .BagEntry v n :: xs, h => .cons (h v n List.mem_cons_self)
      (ebt_refl xs fun a n ha => h a n (List.mem_cons_of_mem _ ha))

theorem emt_refl : ∀ xs : List MapEntry,
    (∀ k v, MapEntry.MapEntry k v ∈ xs → EVT k k ∧ EVT v v) → EMT xs xs
  | [], _ => .nil
  | .MapEntry k v :: xs, h => .cons (h k v List.mem_cons_self).1 (h k v List.mem_cons_self).2
      (emt_refl xs fun a b ha => h a b (List.mem_cons_of_mem _ ha))

theorem vl_refl (vars : List Binding) (x : Id) (h : ∀ v, lookup_var vars x = .Ok v → EVT v v) :
    VL (lookup_var vars x) (lookup_var vars x) := by
  cases hl : lookup_var vars x
  · exact .ok (h _ hl)
  · exact .stuck
  · exact absurd hl (lookup_not_oof _ _)

theorem evt_refl_k : ∀ (s : Nat) (v : Value), sizeOf v < s → EVT v v := by
  intro s
  induction s with
  | zero => intro v hs; omega
  | succ s ih =>
    intro v hs
    cases v
    case ClosureV ps b env =>
      obtain ⟨tys, vars⟩ := env
      refine .closure (S := Scope.all) (prs_refl (ter_refl tys) ps fun _ => trivial)
        (er_refl (ter_refl tys) b fun _ => .inr trivial)
        (fun x _ => vl_refl _ _ fun v hl => ih v ?_) (Local.Agree.refl _ _)
          (Local.Agree.refl _ _)
      have := lookup_size hl
      simp at hs
      omega
    case PropV t env =>
      obtain ⟨tys, vars⟩ := env
      refine .prop (S := Scope.all) (er_refl (ter_refl tys) t fun _ => trivial)
        (fun x _ => vl_refl _ _ fun v hl => ih v ?_) (Local.Agree.refl _ _)
          (Local.Agree.refl _ _)
      have := lookup_size hl
      simp at hs
      omega
    case TupleV vs =>
      simp at hs
      exact .tuple (evts_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega))
    case SetV t xs =>
      simp at hs
      exact .set (evts_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega)) rfl
    case ADTV c tps vs =>
      simp at hs
      exact .adt (evts_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega))
    case ArrayV vs =>
      simp at hs
      exact .array (evts_refl _ fun v hv => ih v (by have := List.sizeOf_lt_of_mem hv; omega))
    case BagV t xs =>
      simp at hs
      refine .bag (ebt_refl _ fun v n hv => ih v ?_) rfl
      have := List.sizeOf_lt_of_mem hv
      rw [BagEntry.BagEntry.sizeOf_spec] at this
      omega
    case MapV k t xs d =>
      simp at hs
      refine .map (emt_refl _ fun a b hv => ?_) (ih d (by omega)) rfl rfl
      have := List.sizeOf_lt_of_mem hv
      rw [MapEntry.MapEntry.sizeOf_spec] at this
      exact ⟨ih a (by omega), ih b (by omega)⟩
    all_goals exact .scalar rfl

theorem EVT.refl (v : Value) : EVT v v := evt_refl_k _ v (Nat.lt_succ_self _)

theorem EVTs.refl (vs : List Value) : EVTs vs vs := evts_refl vs fun v _ => .refl v

theorem VRT.refl (S : Scope) (vars : List Binding) : VRT S vars vars :=
  fun x _ => vl_refl _ _ fun v _ => .refl v

end Stainless.Instance
