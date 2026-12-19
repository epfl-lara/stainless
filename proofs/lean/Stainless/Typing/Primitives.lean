/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Programs

/-!
# Strict operations in the judgment

Most of Stainless's operations evaluate their operands, and then compute their value from the
operands' values. `UnStrict`, `BinStrict` and `TernStrict` state that an expression of one,
two or three operands does so, by a function `g` of the fuel and of the operands' values (the
fuel is that of the oracle's comparisons, for the operations on sets, bags and maps). The rules
`Typed.un`, `Typed.bin` and `Typed.tern` type such an operation where `g` returns a value of the
result type on values of the operands' types: they are the judgment's `op` rule, and the
type checker's rules for the operations are their instances.
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable (O : Oracle) (P : Program)

/-- The expression `mk a` evaluates `a`, and then computes its value from `a`'s by `g`. -/
def UnStrict (mk : Expr → Expr) (g : Int → Value → Result Value) : Prop :=
  ∀ fuel env a v, eval O.lowA P true fuel env a = .Ok v → eval O.lowA P true fuel env (mk a) = g fuel v

/-- The expression `mk a b` evaluates `a` and `b`, and then computes its value from theirs. -/
def BinStrict (mk : Expr → Expr → Expr) (g : Int → Value → Value → Result Value) : Prop :=
  ∀ fuel env a b v w, eval O.lowA P true fuel env a = .Ok v → eval O.lowA P true fuel env b = .Ok w →
    eval O.lowA P true fuel env (mk a b) = g fuel v w

/-- The expression `mk a b c` evaluates `a`, `b` and `c`, and then computes its value from
theirs. -/
def TernStrict (mk : Expr → Expr → Expr → Expr)
    (g : Int → Value → Value → Value → Result Value) : Prop :=
  ∀ fuel env a b c u v w, eval O.lowA P true fuel env a = .Ok u → eval O.lowA P true fuel env b = .Ok v →
    eval O.lowA P true fuel env c = .Ok w → eval O.lowA P true fuel env (mk a b c) = g fuel u v w

/-- `g` eventually returns `r`, at every fuel from some fuel on. -/
def Eventually (g : Int → Result Value) (r : Value) : Prop := ∃ n, ∀ m, n ≤ m → g m = .Ok r

end

section
variable {O : Oracle} {P : Program}

theorem Eventually.pure {g : Result Value} {r : Value} (h : g = .Ok r) :
    Eventually (fun _ => g) r := ⟨0, fun _ _ => h⟩

/-- A value has a primitive type exactly when its shape is one of the type's. -/
theorem Prim.hasType_iff {A : Ty} (h : Prim A) {env : Env} {v : Value} :
    HasType O P env v A ↔ prim_has_type v A = true := by
  constructor
  · intro hv
    have := hv.rhs (Oracle.consistent_fillA fun _ => false) (Oracle.respecting_fillA fun _ _ _ => rfl)
    cases h <;> simpa only [Oracle.rhsWith] using this
  · intro hv
    exact Oracle.DetA.leaf fun _ _ => by cases h <;> simpa only [Oracle.rhsWith] using hv

theorem evals_un (hO : O.Sound) {mk : Expr → Expr} {g : Int → Value → Result Value}
    (hs : UnStrict O P mk g) {env : Env} {a : Expr} {v r : Value} (ha : Evals O P env a v)
    (hg : Eventually (g · v) r) : Evals O P env (mk a) r := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨k, hk⟩ := hg
  refine ⟨max n k, ?_⟩
  rw [hs _ _ _ _ (eval_mono hO (Int.le_max_left n k) hn)]
  exact hk _ (Int.le_max_right n k)

theorem evals_bin (hO : O.Sound) {mk : Expr → Expr → Expr}
    {g : Int → Value → Value → Result Value} (hs : BinStrict O P mk g) {env : Env} {a b : Expr}
    {v w r : Value} (ha : Evals O P env a v) (hb : Evals O P env b w)
    (hg : Eventually (g · v w) r) : Evals O P env (mk a b) r := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  obtain ⟨k, hk⟩ := hg
  refine ⟨max (max n m) k, ?_⟩
  rw [hs _ _ _ _ _ _ (eval_mono hO (by omega) hn) (eval_mono hO (by omega) hm)]
  exact hk _ (by omega)

theorem evals_tern (hO : O.Sound) {mk : Expr → Expr → Expr → Expr}
    {g : Int → Value → Value → Value → Result Value} (hs : TernStrict O P mk g) {env : Env}
    {a b c : Expr} {u v w r : Value} (ha : Evals O P env a u) (hb : Evals O P env b v)
    (hc : Evals O P env c w) (hg : Eventually (g · u v w) r) :
    Evals O P env (mk a b c) r := by
  obtain ⟨n, hn⟩ := ha
  obtain ⟨m, hm⟩ := hb
  obtain ⟨l, hl⟩ := hc
  obtain ⟨k, hk⟩ := hg
  refine ⟨max (max n m) (max l k), ?_⟩
  rw [hs _ _ _ _ _ _ _ _ (eval_mono hO (by omega) hn) (eval_mono hO (by omega) hm)
    (eval_mono hO (by omega) hl)]
  exact hk _ (by omega)

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- An operation of one operand, which `g` computes from the operand's value, has the type `T`
where `g` returns a value of `T` on the values of the operand's type. -/
theorem Typed.un (hO : O.Sound) {mk : Expr → Expr} {g : Int → Value → Result Value}
    (hs : UnStrict O P mk g) {a : Expr} {A T : Ty} (ha : Typed O P S C Φ Γ a A)
    (hg : ∀ env, Sat O P Γ env → Φ env → ∀ v, Evals O P env a v → HasType O P env v A →
      ∃ r, Eventually (g · v) r ∧ HasType O P env r T) :
    Typed O P S C Φ Γ (mk a) T :=
  .op (args := [a]) (As := [A]) rfl (Typed.single ha) fun env hs' hφ vs hvs hts => by
    obtain ⟨v, vs', rfl, hv, -⟩ := evalsList_cons_inv hvs
    cases hts with
    | cons hA _ =>
      obtain ⟨r, hr, hT⟩ := hg env hs' hφ v hv hA
      exact ⟨r, evals_un hO hs hv hr, hT⟩

/-- An operation of two operands, which `g` computes from the operands' values. -/
theorem Typed.bin (hO : O.Sound) {mk : Expr → Expr → Expr}
    {g : Int → Value → Value → Result Value} (hs : BinStrict O P mk g) {a b : Expr}
    {A B T : Ty} (ha : Typed O P S C Φ Γ a A) (hb : Typed O P S C Φ Γ b B)
    (hg : ∀ env, Sat O P Γ env → Φ env → ∀ v w, Evals O P env a v → Evals O P env b w →
      HasType O P env v A → HasType O P env w B →
      ∃ r, Eventually (g · v w) r ∧ HasType O P env r T) :
    Typed O P S C Φ Γ (mk a b) T :=
  .op (args := [a, b]) (As := [A, B]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ha
    · exact hb) fun env hs' hφ vs hvs hts => by
    obtain ⟨v, vs', rfl, hv, hvs'⟩ := evalsList_cons_inv hvs
    obtain ⟨w, vs'', rfl, hw, -⟩ := evalsList_cons_inv hvs'
    cases hts with
    | cons hA hts =>
      cases hts with
      | cons hB _ =>
        obtain ⟨r, hr, hT⟩ := hg env hs' hφ v w hv hw hA hB
        exact ⟨r, evals_bin hO hs hv hw hr, hT⟩

/-- An operation of three operands, which `g` computes from the operands' values. -/
theorem Typed.tern (hO : O.Sound) {mk : Expr → Expr → Expr → Expr}
    {g : Int → Value → Value → Value → Result Value} (hs : TernStrict O P mk g)
    {a b c : Expr} {A B D T : Ty} (ha : Typed O P S C Φ Γ a A) (hb : Typed O P S C Φ Γ b B)
    (hc : Typed O P S C Φ Γ c D)
    (hg : ∀ env, Sat O P Γ env → Φ env → ∀ u v w, Evals O P env a u → Evals O P env b v →
      Evals O P env c w → HasType O P env u A → HasType O P env v B → HasType O P env w D →
      ∃ r, Eventually (g · u v w) r ∧ HasType O P env r T) :
    Typed O P S C Φ Γ (mk a b c) T :=
  .op (args := [a, b, c]) (As := [A, B, D]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ha
    · exact hb
    · exact hc) fun env hs' hφ vs hvs hts => by
    obtain ⟨u, vs', rfl, hu, hvs'⟩ := evalsList_cons_inv hvs
    obtain ⟨v, vs'', rfl, hv, hvs''⟩ := evalsList_cons_inv hvs'
    obtain ⟨w, vs''', rfl, hw, -⟩ := evalsList_cons_inv hvs''
    cases hts with
    | cons hA hts =>
      cases hts with
      | cons hB hts =>
        cases hts with
        | cons hD _ =>
          obtain ⟨r, hr, hT⟩ := hg env hs' hφ u v w hu hv hw hA hB hD
          exact ⟨r, evals_tern hO hs hu hv hw hr, hT⟩

end

end Stainless.Typing
