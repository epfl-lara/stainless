/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Correct

namespace GenC.TailRec.Control

/-- TailRecTransformer.guardedLoop: every path in the recursive arm
    ends with a return or a continue. Check the body *without* that redundant continue. -/
def stepWithContinue : Code → Option Code
  | .stop => some (.jump .cont .stop)
  | .ret e k => some (.ret e k)
  | .branch q a b .stop => do
    return .branch q (← stepWithContinue a) (← stepWithContinue b) .stop
  | .act e k => (stepWithContinue k).map (.act e)
  | .decl x e k => (stepWithContinue k).map (.decl x e)
  | .save e k => (stepWithContinue k).map (.save e)
  | .copy i k => (stepWithContinue k).map (.copy i)
  | _ => none

variable {V W : Type} {op : Ops V W} {call : Call V W} {s : Frame V W} {r : Result V W}
  {c step : Code}

private theorem unroll {e : Term} {a b : Code}
    (h : Run op call (.branch e a b .stop) s r) :
    ∃ v t, Eval op s.params e s.store v t ∧
      Run op call (select (op.truth v) a b) { s with store := t } r := by
  cases h with
  | branch he hb hk => cases hk; exact ⟨_, _, he, hb⟩
  | leave he hb _ => exact ⟨_, _, he, hb⟩

/-- Removing a final continue turns it into normal completion. Any
    early return still has exactly the same value and world. -/
inductive Ends (op : Ops V W) (call : Call V W) (c : Code) (s : Frame V W) : Result V W → Prop where
  | next : Run op call c s (.normal t) → Ends op call c s (.jump .cont t)
  | ret : Run op call c s (.ret v w) → Ends op call c s (.ret v w)

theorem stripContinue (ok : stepWithContinue step = some c) (h : Run op call c s r) :
    Ends op call step s r := by
  induction step generalizing c s with
  | stop =>
    simp [stepWithContinue] at ok
    subst c
    cases h
    exact .next .stop
  | ret =>
    simp [stepWithContinue] at ok
    subst c
    cases h with
    | ret he => exact .ret (.ret he)
  | branch e a b k ia ib _ =>
    cases k <;> try contradiction
    cases ha : stepWithContinue a <;> cases hb : stepWithContinue b <;> simp [stepWithContinue, ha, hb] at ok
    subst c
    obtain ⟨v, t, he, h⟩ := unroll h
    have path : Ends op call (select (op.truth v) a b) { s with store := t } r := by
      cases ht : op.truth v <;> rw [ht] at h
      · exact ib hb h
      · exact ia ha h
    cases path with
    | next hp => exact .next (.branch he hp .stop)
    | ret hp => exact .ret (.leave he hp (by simp))
  | act e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | act he hn =>
      cases ih hk hn with
      | next h => exact .next (.act he h)
      | ret h => exact .ret (.act he h)
  | decl x e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | decl he hn =>
      cases ih hk hn with
      | next h => exact .next (.decl he h)
      | ret h => exact .ret (.decl he h)
    | uninit hn =>
      cases ih hk hn with
      | next h => exact .next (.uninit h)
      | ret h => exact .ret (.uninit h)
  | save e k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | save he hn =>
      cases ih hk hn with
      | next h => exact .next (.save he h)
      | ret h => exact .ret (.save he h)
  | copy i k ih =>
    simp [stepWithContinue] at ok
    obtain ⟨_, hk, rfl⟩ := ok
    cases h with
    | copy he hn =>
      cases ih hk hn with
      | next h => exact .next (.copy he h)
      | ret h => exact .ret (.copy he h)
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
  | early : Eval op ps g.test (enter ps w).store v t → op.truth v = g.polarity →
      Run op (NoCall V W) g.step ⟨ps, t, []⟩ (.ret res out) → While op g unit ps w res out
  | done : Eval op ps g.test (enter ps w).store v t → op.truth v ≠ g.polarity →
      Run op (NoCall V W) g.exit ⟨ps, t, []⟩ (.ret res out) → While op g unit ps w res out
  | fall : Eval op ps g.test (enter ps w).store v t → op.truth v ≠ g.polarity →
      Run op (NoCall V W) g.exit ⟨ps, t, []⟩ (.normal u) → unit = true →
      While op g unit ps w op.unit u.store.world

def header (g : Guard) (k : Code) :=
  if g.polarity then Code.branch g.test k g.exit .stop
  else Code.branch g.test g.exit k .stop

private theorem splitGuard {g : Guard} {k : Code}
    (ok : stepWithContinue g.step = some k) (h : Run op call (header g k) s r) :
    ∃ v t, Eval op s.params g.test s.store v t ∧
      ((op.truth v = g.polarity ∧ Ends op call g.step { s with store := t } r) ∨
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
    obtain ⟨_, _, he, (⟨ht, hx⟩ | ⟨hf, h⟩)⟩ := splitGuard ok h
    · cases hx with | ret h => exact .early he ht h
    exact .done he hf h
  | fall hu h =>
    obtain ⟨_, _, he, (⟨ht, hx⟩ | ⟨hf, h⟩)⟩ := splitGuard ok h
    · cases hx
    exact .fall he hf h hu
  | next h _ _ ih =>
    obtain ⟨_, _, he, (⟨ht, hx⟩ | ⟨_, h⟩)⟩ := splitGuard ok h
    · cases hx with | next h => exact .next he ht h ih
    · generalize g.exit = base at fin h
      cases base <;> first | contradiction | cases h


/-- Attach the rest of a block to the empty arm of a leading early
    exit. Either orientation is possible after comparison normalization. -/
private def fill (k : Code) : Code → Code
  | .stop => k
  | c => c

def fuse : Code → Code
  | .branch e a b k =>
    if terminal a && terminal b then .branch e (fill k a) (fill k b) .stop
    else .branch e a b k
  | c => c

private theorem fuseRun {e : Term} {a b k : Code} (ok : terminal a && terminal b)
    (h : Run op call (.branch e a b k) s r) :
    Run op call (.branch e (fill k a) (fill k b) .stop) s r := by
  have simple (v : V) : terminal (select (op.truth v) a b) := by
    cases op.truth v
    · exact (Bool.and_eq_true_iff.mp ok).2
    · exact (Bool.and_eq_true_iff.mp ok).1
  cases h with
  | @branch _ val _ _ _ _ _ _ _ he hb hk =>
    have hs := simple val
    have empty : select (op.truth val) a b = .stop := by
      generalize select (op.truth val) a b = arm at hs hb ⊢
      cases arm <;> first | rfl | contradiction | cases hb
    rw [empty] at hb
    cases hb
    cases r with
    | normal => exact .branch he (by rw [← select_map (fill k), empty]; exact hk) .stop
    | ret | jump => exact .leave he (by rw [← select_map (fill k), empty]; exact hk) (by simp)
  | @leave _ val _ _ _ _ _ _ he hb hx =>
    refine .leave he ?_ hx
    rw [← select_map (fill k)]
    generalize select (op.truth val) a b = arm at hb ⊢
    cases arm <;> try exact hb
    cases hb; exact False.elim (hx _ rfl)

theorem Run.fuse (h : Run op call c s r) : Run op call (Control.fuse c) s r := by
  unfold Control.fuse
  split
  · split
    · exact fuseRun (by assumption) h
    · exact h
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
