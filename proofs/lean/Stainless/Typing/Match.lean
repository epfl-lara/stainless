/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Semantic

/-!
# Pattern matching

The rules of a `match`, on the values that evaluation gives. A `match` returns what its cases
do on the scrutinee's value (`evals_match`). The cases are tried in order: one whose pattern
matches and whose guard holds returns what its right-hand side does where the pattern's
variables are bound (`casesEval_hit`, `casesEval_hit_guard`), and one whose pattern doesn't
match, or whose guard is false, leaves the value to the next cases (`casesEval_miss`,
`casesEval_guard_false`).

The patterns of algebraic data types and tuples: a wildcard matches every value, a constructor
pattern matches the values of its constructor whose fields match its sub-patterns, and no value
of another constructor, and a tuple pattern matches the tuples whose components match.

The right-hand side is typed where the pattern's variables are bound, so a rule for the type of
a `match` takes the type of each right-hand side in that environment.
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable (O : Oracle) (P : Program)

/-- Matching `v` against `p` gives `m`: the bindings of the pattern's variables, or none when
the pattern doesn't match. -/
def Matches (env : Env) (v : Value) (p : Pattern) (m : Option (List Binding)) : Prop :=
  ∃ fuel, match_pattern O.lowA P true fuel env v p = .Ok m

def MatchesAll (env : Env) (vs : List Value) (ps : List Pattern) (m : Option (List Binding)) :
    Prop :=
  ∃ fuel, match_patterns O.lowA P true fuel env vs ps = .Ok m

/-- The cases return `r` on the value `v`. -/
def CasesEval (env : Env) (v : Value) (cases : List MatchCase) (r : Value) : Prop :=
  ∃ fuel, eval_cases O.lowA P true fuel env v cases .Stuck = .Ok r

end

section
variable {O : Oracle} {P : Program}

theorem pattern_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {v : Value}
    {p : Pattern} {r : Option (List Binding)} (h : match_pattern O.lowA P true n env v p = .Ok r) :
    match_pattern O.lowA P true m env v p = .Ok r :=
  (le_pattern (sizeOf p + 1) (fun e _ env => eval_mono_all hO.toSoundRest.lowA hnm e env) (call_mono_all hO.toSoundRest.lowA hnm)
    (value_eq_mono_all hO.toSoundRest.lowA hnm) p (by omega) env v).ok h

theorem patterns_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {vs : List Value}
    {ps : List Pattern} {r : Option (List Binding)} (h : match_patterns O.lowA P true n env vs ps = .Ok r) :
    match_patterns O.lowA P true m env vs ps = .Ok r :=
  ((le_patterns_k (sizeOf ps + 1) (fun e _ env => eval_mono_all hO.toSoundRest.lowA hnm e env)
    (call_mono_all hO.toSoundRest.lowA hnm) (value_eq_mono_all hO.toSoundRest.lowA hnm) (sizeOf ps + 1)).2.2 ps (by omega)
    (by omega) env vs).ok h

theorem cases_mono (hO : O.Sound) {n m : Int} (hnm : n ≤ m) {env : Env} {v : Value}
    {cs : List MatchCase} {r : Value} (h : eval_cases O.lowA P true n env v cs .Stuck = .Ok r) :
    eval_cases O.lowA P true m env v cs .Stuck = .Ok r :=
  (le_cases (sizeOf cs + 1) (fun e _ env => eval_mono_all hO.toSoundRest.lowA hnm e env) (call_mono_all hO.toSoundRest.lowA hnm)
    (value_eq_mono_all hO.toSoundRest.lowA hnm) (Le.refl _) cs (by omega) env v).ok h

/-! ## Patterns -/

theorem matches_wildcard {env : Env} {v : Value} {b : Option Id} :
    Matches O P env v (.WildcardPattern b) (some (bind_binder b v [])) :=
  ⟨0, by rw [match_pattern]⟩

theorem matchesAll_nil {env : Env} : MatchesAll O P env [] [] (some []) :=
  ⟨0, by rw [match_patterns]⟩

theorem matchesAll_cons (hO : O.Sound) {env : Env} {v : Value} {vs : List Value} {p : Pattern}
    {ps : List Pattern} {bs cs : List Binding} (h : Matches O P env v p (some bs))
    (hs : MatchesAll O P env vs ps (some cs)) :
    MatchesAll O P env (v :: vs) (p :: ps) (some (append_env bs cs)) := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := hs
  refine ⟨max n k, ?_⟩
  rw [match_patterns, pattern_mono hO (by omega) hn]
  dsimp only
  rw [patterns_mono hO (by omega) hk]

/-- A pattern that doesn't match makes the patterns not match. -/
theorem matchesAll_cons_none {env : Env} {v : Value} {vs : List Value} {p : Pattern}
    {ps : List Pattern} (h : Matches O P env v p none) :
    MatchesAll O P env (v :: vs) (p :: ps) none := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [match_patterns, hn]⟩

theorem matchesAll_cons_rest_none (hO : O.Sound) {env : Env} {v : Value} {vs : List Value}
    {p : Pattern} {ps : List Pattern} {bs : List Binding} (h : Matches O P env v p (some bs))
    (hs : MatchesAll O P env vs ps none) : MatchesAll O P env (v :: vs) (p :: ps) none := by
  obtain ⟨n, hn⟩ := h
  obtain ⟨k, hk⟩ := hs
  refine ⟨max n k, ?_⟩
  rw [match_patterns, pattern_mono hO (by omega) hn]
  dsimp only
  rw [patterns_mono hO (by omega) hk]

/-- A constructor pattern matches the values of its constructor whose fields match its
sub-patterns. -/
theorem matches_adt {env : Env} {c : Id} {tps : List Ty} {vs : List Value} {b : Option Id}
    {subs : List Pattern} {m : Option (List Binding)} (h : MatchesAll O P env vs subs m) :
    Matches O P env (.ADTV c tps vs) (.ADTPattern b c subs) (add_binder b (.ADTV c tps vs) m) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [match_pattern]; simp [hn]⟩

/-- A constructor pattern matches no value of another constructor. -/
theorem matches_adt_ne {env : Env} {c d : Id} {tps : List Ty} {vs : List Value} {b : Option Id}
    {subs : List Pattern} (h : c ≠ d) :
    Matches O P env (.ADTV d tps vs) (.ADTPattern b c subs) none :=
  ⟨0, by rw [match_pattern]; simp [h]⟩

/-- A tuple pattern matches the tuples whose components match its sub-patterns. -/
theorem matches_tuple {env : Env} {vs : List Value} {b : Option Id} {subs : List Pattern}
    {m : Option (List Binding)} (h : MatchesAll O P env vs subs m) :
    Matches O P env (.TupleV vs) (.TuplePattern b subs) (add_binder b (.TupleV vs) m) := by
  obtain ⟨n, hn⟩ := h
  exact ⟨n, by rw [match_pattern]; simp [hn]⟩

/-! ## Cases -/

/-- A case whose pattern matches, without a guard, returns what its right-hand side does where
the pattern's variables are bound. -/
theorem casesEval_hit (hO : O.Sound) {tys : List TypeBinding} {vars : List Binding} {v : Value}
    {pat : Pattern} {rhs : Expr} {rest : List MatchCase} {bs : List Binding} {r : Value}
    (hm : Matches O P (.Env tys vars) v pat (some bs))
    (hr : Evals O P (.Env tys (append_env bs vars)) rhs r) :
    CasesEval O P (.Env tys vars) v (.MatchCase pat none rhs :: rest) r := by
  obtain ⟨n, hn⟩ := hm
  obtain ⟨k, hk⟩ := hr
  refine ⟨max n k, ?_⟩
  rw [eval_cases, pattern_mono hO (by omega) hn]
  exact eval_mono hO (by omega) hk

/-- A case whose pattern matches and whose guard holds. -/
theorem casesEval_hit_guard (hO : O.Sound) {tys : List TypeBinding} {vars : List Binding}
    {v : Value} {pat : Pattern} {g rhs : Expr} {rest : List MatchCase} {bs : List Binding}
    {r : Value} (hm : Matches O P (.Env tys vars) v pat (some bs))
    (hg : Evals O P (.Env tys (append_env bs vars)) g (.BoolV true))
    (hr : Evals O P (.Env tys (append_env bs vars)) rhs r) :
    CasesEval O P (.Env tys vars) v (.MatchCase pat (some g) rhs :: rest) r := by
  obtain ⟨n, hn⟩ := hm
  obtain ⟨j, hj⟩ := hg
  obtain ⟨k, hk⟩ := hr
  refine ⟨max (max n j) k, ?_⟩
  rw [eval_cases, pattern_mono hO (by omega) hn]
  dsimp only
  rw [eval_bool_ok.mpr (eval_mono hO (by omega) hj)]
  simpa using eval_mono hO (by omega) hk

/-- A case whose pattern doesn't match leaves the value to the next cases. -/
theorem casesEval_miss (hO : O.Sound) {env : Env} {v : Value} {pat : Pattern}
    {g : Option Expr} {rhs : Expr} {rest : List MatchCase} {r : Value}
    (hm : Matches O P env v pat none) (hr : CasesEval O P env v rest r) :
    CasesEval O P env v (.MatchCase pat g rhs :: rest) r := by
  obtain ⟨n, hn⟩ := hm
  obtain ⟨k, hk⟩ := hr
  refine ⟨max n k, ?_⟩
  rw [eval_cases, pattern_mono hO (by omega) hn]
  exact cases_mono hO (by omega) hk

/-- A case whose guard is false leaves the value to the next cases. -/
theorem casesEval_guard_false (hO : O.Sound) {tys : List TypeBinding} {vars : List Binding}
    {v : Value} {pat : Pattern} {g rhs : Expr} {rest : List MatchCase} {bs : List Binding}
    {r : Value} (hm : Matches O P (.Env tys vars) v pat (some bs))
    (hg : Evals O P (.Env tys (append_env bs vars)) g (.BoolV false))
    (hr : CasesEval O P (.Env tys vars) v rest r) :
    CasesEval O P (.Env tys vars) v (.MatchCase pat (some g) rhs :: rest) r := by
  obtain ⟨n, hn⟩ := hm
  obtain ⟨j, hj⟩ := hg
  obtain ⟨k, hk⟩ := hr
  refine ⟨max (max n j) k, ?_⟩
  rw [eval_cases, pattern_mono hO (by omega) hn]
  dsimp only
  rw [eval_bool_ok.mpr (eval_mono hO (by omega) hj)]
  simpa using cases_mono hO (by omega) hk

/-- A `match` returns what its cases do on the scrutinee's value. -/
theorem evals_match (hO : O.Sound) {env : Env} {s : Expr} {cases : List MatchCase} {v r : Value}
    (hs : Evals O P env s v) (hc : CasesEval O P env v cases r) :
    Evals O P env (.MatchExpr s cases) r := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨k, hk⟩ := hc
  refine ⟨max n k, ?_⟩
  rw [eval, eval_mono hO (by omega) hn]
  exact cases_mono hO (by omega) hk

/-- The type of a `match`: that of the right-hand side that the cases select, which the rules
of the cases give in the environment where the pattern's variables are bound. -/
theorem reduces_match (hO : O.Sound) {env : Env} {s : Expr} {cases : List MatchCase}
    {v r : Value} {T : Ty} (hs : Evals O P env s v) (hc : CasesEval O P env v cases r)
    (ht : HasType O P env r T) : Reduces O P env (.MatchExpr s cases) T :=
  ⟨r, evals_match hO hs hc, ht⟩

end

end Stainless.Typing
