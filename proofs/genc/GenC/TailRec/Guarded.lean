/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Correct

namespace GenC.TailRec.Control

/-- TailRecTransformer.guardedLoop: one arm is straight-line code followed
    by continue. Check the body *without* that redundant continue. -/
def stepWithContinue : Code → Option Code
  | .stop => some (.jump .cont .stop)
  | .act e k => (stepWithContinue k).map (.act e)
  | .decl x e k => (stepWithContinue k).map (.decl x e)
  | .save e k => (stepWithContinue k).map (.save e)
  | .copy i k => (stepWithContinue k).map (.copy i)
  | _ => none

variable {V W : Type} {op : Ops V W} {call : Call V W} {s : Frame V W} {r : Result V W}
  {c step : Code}

theorem stripContinue (ok : stepWithContinue step = some c) (h : Run op call c s r) :
    ∃ t, r = .jump .cont t ∧ Run op call step s (.normal t) := by
  induction step generalizing c s with
  | stop =>
    simp [stepWithContinue] at ok
    subst c
    cases h
    exact ⟨_, rfl, .stop⟩
  | act e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | act he hn =>
      obtain ⟨u, hu, h⟩ := ih hk hn
      exact ⟨_, hu, .act he h⟩
  | decl x e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | decl he hn =>
      obtain ⟨u, hu, h⟩ := ih hk hn
      exact ⟨_, hu, .decl he h⟩
    | uninit hn =>
      obtain ⟨u, hu, h⟩ := ih hk hn
      exact ⟨_, hu, .uninit h⟩
  | save e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | save he hn =>
      obtain ⟨u, hu, h⟩ := ih hk hn
      exact ⟨_, hu, .save he h⟩
  | copy i k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | copy he hn =>
      obtain ⟨u, hu, h⟩ := ih hk hn
      exact ⟨_, hu, .copy he h⟩
  | _ => contradiction

structure Guard where
  test : Term
  polarity : Bool
  step : Code
  exit : Code
  deriving DecidableEq, Repr

/-- A conventional while followed by the base case. The guard's effects
    are visible in both the body and the epilogue. -/
inductive While (op : Ops V W) (g : Guard) (unit : Bool) : Call V W where
  | next : Eval op ps g.test (enter ps w).store v t → op.truth v = g.polarity →
      Run op (NoCall V W) g.step ⟨ps, t, []⟩ (.normal u) →
      While op g unit u.params u.store.world res out → While op g unit ps w res out
  | done : Eval op ps g.test (enter ps w).store v t → op.truth v ≠ g.polarity →
      Run op (NoCall V W) g.exit ⟨ps, t, []⟩ (.ret res out) → While op g unit ps w res out
  | fall : Eval op ps g.test (enter ps w).store v t → op.truth v ≠ g.polarity →
      Run op (NoCall V W) g.exit ⟨ps, t, []⟩ (.normal u) → unit = true →
      While op g unit ps w op.unit u.store.world

def header (g : Guard) (k : Code) :=
  if g.polarity then Code.branch g.test k g.exit .stop
  else Code.branch g.test g.exit k .stop

private theorem unroll {e : Term} {a b : Code}
    (h : Run op call (.branch e a b .stop) s r) :
    ∃ v t, Eval op s.params e s.store v t ∧
      Run op call (select (op.truth v) a b) { s with store := t } r := by
  cases h with
  | branch he hb hk => cases hk; exact ⟨_, _, he, hb⟩
  | leave he hb _ => exact ⟨_, _, he, hb⟩

private theorem splitGuard {g : Guard} {k : Code}
    (ok : stepWithContinue g.step = some k) (h : Run op call (header g k) s r) :
    ∃ v t, Eval op s.params g.test s.store v t ∧
      ((op.truth v = g.polarity ∧ ∃ u, r = .jump .cont u ∧
        Run op call g.step { s with store := t } (.normal u)) ∨
       (op.truth v ≠ g.polarity ∧ Run op call g.exit { s with store := t } r)) := by
  unfold header at h
  split at h <;> rename_i pol <;> obtain ⟨v, t, he, hb⟩ := unroll h <;>
    refine ⟨v, t, he, ?_⟩ <;> cases ht : op.truth v <;> rw [ht] at hb
  · exact .inr ⟨by simp [pol], hb⟩
  · exact .inl ⟨pol.symm, stripContinue ok hb⟩
  · exact .inl ⟨by simp_all, stripContinue ok hb⟩
  · exact .inr ⟨Ne.symm pol, hb⟩

def terminal : Code → Bool
  | .ret .. | .stop => true
  | _ => false

theorem guarded_correct {g : Guard} {k : Code} {unit : Bool} {args : List V}
    {w w' : W} {v : V} (ok : stepWithContinue g.step = some k) (fin : terminal g.exit)
    (h : Iterations op (header g k) none unit args w v w') : While op g unit args w v w' := by
  induction h with
  | ret h =>
    obtain ⟨_, _, he, (⟨_, _, hx, _⟩ | ⟨hf, h⟩)⟩ := splitGuard ok h
    · contradiction
    exact .done he hf h
  | fall hu h =>
    obtain ⟨_, _, he, (⟨_, _, hx, _⟩ | ⟨hf, h⟩)⟩ := splitGuard ok h
    · contradiction
    exact .fall he hf h hu
  | next h _ _ ih =>
    obtain ⟨_, _, he, (⟨ht, _, hx, h⟩ | ⟨_, h⟩)⟩ := splitGuard ok h
    · cases hx; exact .next he ht h ih
    · generalize g.exit = base at fin h
      cases base <;> first | contradiction | cases h


/-- A leading early exit and the rest of a block can also form an if/else.
    Restrict this rule to a direct return so the suffix cannot be lost. -/
def fuse : Code → Code
  | .branch e (.ret v dead) .stop k => .branch e (.ret v dead) k .stop
  | c => c

private theorem fuseRun {e : Term} {v : Rhs} {dead k : Code}
    (h : Run op call (.branch e (.ret v dead) .stop k) s r) :
    Run op call (.branch e (.ret v dead) k .stop) s r := by
  cases h with
  | @branch _ val _ _ _ _ _ _ _ he hb hk =>
    cases ht : op.truth val <;> rw [ht] at hb
    · cases hb
      cases r with
      | normal => exact .branch he (by rw [ht]; exact hk) .stop
      | ret | jump => exact .leave he (by rw [ht]; exact hk) (by simp)
    · cases hb
  | @leave _ val _ _ _ _ _ _ he hb hx =>
    cases ht : op.truth val <;> rw [ht] at hb
    · cases hb; exact False.elim (hx _ rfl)
    · exact .leave he (by rw [ht]; exact hb) hx

theorem Run.fuse (h : Run op call c s r) : Run op call (Control.fuse c) s r := by
  unfold Control.fuse
  split
  · exact fuseRun h
  · exact h

theorem Iterations.map {b b' : Code} {label : Option String} {unit : Bool}
    {ps : List V} {w out : W} {v : V}
    (f : ∀ {s r}, Run op (NoCall V W) b s r → Run op (NoCall V W) b' s r)
    (h : Iterations op b label unit ps w v out) : Iterations op b' label unit ps w v out := by
  induction h with
  | ret h => exact .ret (f h)
  | fall hu h => exact .fall hu (f h)
  | next h hj _ ih => exact .next (f h) hj ih

end GenC.TailRec.Control
