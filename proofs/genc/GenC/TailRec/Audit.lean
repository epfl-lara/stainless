/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Guarded

namespace GenC.TailRec.Control

/-- Distinguish simplification alone, the general labelled loop, and the
    guarded loop with a separate epilogue. -/
inductive Target where
  | plain (body : Code)
  | forever (label : Option String) (body : Code)
  | guarded (g : Guard)
  deriving DecidableEq, Repr

structure Pair where
  name : String
  arity : Nat
  unit : Bool
  source : Code
  target : Target
  deriving Repr

def audit (p : Pair) : Bool :=
  let loopOK := eligible p.unit (simplify p.source)
  match p.target with
  | .plain c => c == simplify p.source
  | .forever label b =>
    loopOK && closed label b && b == compiled p.source label
  | .guarded g =>
    let body := compiled p.source none
    loopOK && closed none body && terminal g.exit &&
      (stepWithContinue g.step).any fun k => fuse body == header g k

variable {V W : Type} {op : Ops V W} {call call' : Call V W}

def Target.runs (op : Ops V W) (unit : Bool) (arity : Nat) : Target → Call V W
  | .plain c => fun ps w v t => ∃ depth, Invoke op c unit arity depth ps w v t
  | .forever label b => Iterations op b label unit
  | .guarded g => While op g unit

theorem Run.mapCall {c : Code} {s : Frame V W} {r : Result V W}
    (h : Run op call c s r) (f : ∀ {ps w v t}, call ps w v t → call' ps w v t) :
    Run op call' c s r := by
  have lift : ∀ {ps e s v t}, ValueOf op call ps e s v t → ValueOf op call' ps e s v t := by
    intro ps e s v t hv
    cases hv with
    | term he => exact .term he
    | self ha hc => exact .self ha (f hc)
  induction h with
  | stop => exact .stop
  | act he _ ih => exact .act (lift he) ih
  | decl he _ ih => exact .decl (lift he) ih
  | uninit _ ih => exact .uninit ih
  | ret he => exact .ret (lift he)
  | jump => exact .jump
  | branch he _ _ ih ik => exact .branch he ih ik
  | leave he _ hx ih => exact .leave he ih hx
  | done he hf _ ik => exact .done he hf ik
  | again he ht _ hx _ ib ik => exact .again he ht ib hx ik
  | brk he ht _ _ ib ik => exact .brk he ht ib ik
  | marked he ht _ ib => exact .marked he ht ib
  | leaveLoop he ht _ hx ib => exact .leaveLoop he ht ib hx
  | save he _ ih => exact .save he ih
  | copy he _ ih => exact .copy he ih

theorem simplify_correct {body : Code} {unit : Bool} {arity depth : Nat} {ps : List V}
    {w out : W} {v : V} (h : Invoke op body unit arity depth ps w v out) :
    Invoke op (simplify body) unit arity depth ps w v out := by
  induction depth generalizing ps w v out with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨len, r, run, hx⟩ := h
    exact ⟨len, r, run.simplify.mapCall ih, hx⟩

theorem audit_sound {p : Pair} {depth : Nat} {ps : List V} {w out : W} {v : V}
    (ok : audit p) (h : Invoke op p.source p.unit p.arity depth ps w v out) :
    p.target.runs op p.unit p.arity ps w v out := by
  unfold audit at ok
  cases ht : p.target <;> rw [ht] at ok <;> simp only [Bool.and_eq_true, beq_iff_eq] at ok
  · subst_vars
    exact ⟨depth, simplify_correct h⟩
  · obtain ⟨⟨leg, cl⟩, rfl⟩ := ok
    exact correct leg cl h
  · obtain ⟨⟨⟨leg, cl⟩, fin⟩, ok⟩ := ok
    rename_i g
    cases step : stepWithContinue g.step with
    | none => simp [step] at ok
    | some k =>
      simp [step] at ok
      have body := ok
      apply guarded_correct step fin
      rw [← body]
      exact (correct leg cl h).map Run.fuse

end GenC.TailRec.Control
