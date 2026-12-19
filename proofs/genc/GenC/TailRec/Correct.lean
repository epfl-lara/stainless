/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Lower

namespace GenC.TailRec.Control

variable {V W : Type} {op : Ops V W} {call : Call V W} {r : Result V W}
  {s : Frame V W} {c : Code}

/-- A restart from a nested loop must have a real binder. -/
def noGoto : Code → Bool
  | .jump (.gotoLabel _) _ => false
  | .branch _ a b k => noGoto a && noGoto b && noGoto k
  | .loop _ b k => noGoto b && noGoto k
  | .act _ k | .decl _ _ k | .save _ k | .copy _ k => noGoto k
  | _ => true

theorem Run.noGoto (h : Run op call c s r) (ok : Control.noGoto c = true) :
    ∀ l t, r ≠ .jump (.gotoLabel l) t := by
  induction h with
  | stop | ret | marked => simp
  | jump => intro l t he; cases he; contradiction
  | act _ _ ih | decl _ _ ih | uninit _ ih | save _ _ ih | copy _ _ ih => exact ih ok
  | branch _ _ _ _ ih | done _ _ _ ih | brk _ _ _ _ _ ih =>
    simp only [Control.noGoto, Bool.and_eq_true] at ok
    exact ih ok.2
  | @leave e v t a b s r k _ _ _ ih =>
    simp only [Control.noGoto, Bool.and_eq_true] at ok
    apply ih
    cases op.truth v
    · exact ok.1.2
    · exact ok.1.1
  | again _ _ _ _ _ _ ih => exact ih ok
  | leaveLoop _ _ _ _ ih =>
    simp only [Control.noGoto, Bool.and_eq_true] at ok
    exact ih ok.1

def closed (label : Option String) (body : Code) := label.isSome || noGoto body

private theorem bound {label : Option String} {d : Jump} {t : Frame V W}
    (ok : closed label c) (h : Run op call c s (.jump d t))
    (jump : Restart (label.getD "") .cont d) :
    d = .cont ∨ ∃ l, label = some l ∧ d = .gotoLabel l := by
  rcases jump with hj | rfl
  · exact .inl hj
  cases label with
  | none => exact False.elim (h.noGoto ok _ _ rfl)
  | some l => exact .inr ⟨l, rfl, rfl⟩

theorem signature (body : Code) (unit : Bool) (arity depth : Nat) :
    Signature op (Invoke op body unit arity depth) arity unit := by
  cases depth with
  | zero => constructor <;> intros <;> contradiction
  | succ n =>
    constructor
    · intro _ _ _ _ h; exact h.1
    · intro _ _ _ _ h; obtain ⟨_, _, _, _, hv⟩ := h; exact hv

def compiled (body : Code) (label : Option String) :=
  lower (label.getD "") .cont (simplify body)

/-- Forward simulation for every finite successful call, with the same result
    and external state. The induction is on the SIR call stack, independently
    of how many iterations any inner loop runs. -/
theorem correct {body : Code} {unit : Bool} {arity depth : Nat} {args : List V}
    {w w' : W} {v : V} {label : Option String}
    (ok : eligible unit (simplify body)) (cl : closed label (compiled body label))
    (h : Invoke op body unit arity depth args w v w') :
    Iterations op (compiled body label) label unit args w v w' := by
  induction depth generalizing args w v w' with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨len, r, run, exit, hu⟩ := h
    have sig := signature (op := op) body unit arity n
    obtain ⟨q, hq, rel⟩ := run.simplify.lower sig (label.getD "") .cont unit ok ⟨rfl, len⟩
    rcases exit with rfl | ⟨u, s, rfl, rfl⟩
    · cases rel with
      | ret => exact .ret hq
      | explicit hj hc => exact .next hq (bound cl hq hj) (ih hc)
    · rw [hu u]
      cases rel with
      | normal => exact .fall u hq
      | implicit _ hj hc =>
        rw [sig.returns hc u] at hc
        exact .next hq (bound cl hq hj) (ih hc)

end GenC.TailRec.Control
