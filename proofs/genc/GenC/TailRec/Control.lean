/- Copyright 2009-2026 EPFL, Lausanne -/
import Std

/-! Control semantics for GenC SIR and TIR. See ir/TailRec{Simp,}Transformer.scala.
    Non-control expressions are shared up to the renaming of parameters. Their
    interpretation can change both the current locals and the external world. -/
namespace GenC.TailRec.Control

inductive Term where
  | unit
  | localVar (id : String)
  | expr (syntaxTree : String)
  deriving DecidableEq, Repr

inductive Rhs where
  | term (e : Term)
  | self (args : List Term)
  deriving DecidableEq, Repr

inductive Jump where
  -- A marked break is the pair restart = true; break. Only the immediately
  -- enclosing loop reads that private bit, before executing its suffix.
  | brk | marked | cont | gotoLabel (name : String)
  deriving DecidableEq, Repr

/-- Right-associated statement sequences. Retain even unreachable suffixes.
    A save declares the next fresh temporary. A copy reads it by index. -/
inductive Code where
  | stop
  | act (e : Rhs) (next : Code)
  | decl (id : String) (init : Option Rhs) (next : Code)
  | branch (test : Term) (yes no next : Code)
  | loop (test : Term) (body next : Code)
  | ret (e : Rhs) (dead : Code)
  | jump (j : Jump) (dead : Code)
  | save (e : Term) (next : Code)
  | copy (index : Nat) (next : Code)
  deriving DecidableEq, Repr

structure Store (V W : Type) where
  locals : String → Option V
  world : W

structure Frame (V W : Type) where
  params : List V
  store : Store V W
  temps : List V := []

variable {V W : Type}

def enter (args : List V) (w : W) : Frame V W := ⟨args, ⟨fun _ => none, w⟩, []⟩

def Store.bind (s : Store V W) (x : String) (v : Option V) : Store V W :=
  { s with locals := fun y => if y = x then v else s.locals y }

/-- Shared interpretation of non-control expressions, including effects and helper calls.
    Captures are invariant. The private staging cells are inaccessible. -/
structure Ops (V W : Type) where
  unit : V
  truth : V → Bool
  eval : String → List V → Store V W → V → Store V W → Prop

abbrev Call (V W : Type) := List V → W → V → W → Prop

variable (op : Ops V W) (call : Call V W) (ps : List V)

inductive Eval : Term → Store V W → V → Store V W → Prop where
  | unit : Eval .unit s op.unit s
  | read : s.locals x = some v → Eval (.localVar x) s v s
  | expr : op.eval e ps s v t → Eval (.expr e) s v t

inductive Args : List Term → Store V W → List V → Store V W → Prop where
  | nil : Args [] s [] s
  | cons : Eval op ps e s v t → Args es t vs u → Args (e :: es) s (v :: vs) u

inductive ValueOf : Rhs → Store V W → V → Store V W → Prop where
  | term : Eval op ps e s v t → ValueOf (.term e) s v t
  | self : Args op ps es s vs t → call vs t.world v w → ValueOf (.self es) s v { t with world := w }

inductive Result (V W : Type) where
  | normal (s : Frame V W)
  | ret (v : V) (w : W)
  | jump (j : Jump) (s : Frame V W)

def select (b : Bool) (yes no : Code) : Code := if b then yes else no

/-- One invocation. Only a loop catches break and continue. A goto propagates
    until it reaches the labelled outer loop. -/
inductive Run : Code → Frame V W → Result V W → Prop where
  | stop : Run .stop s (.normal s)
  | act : ValueOf op call s.params e s.store v t →
      Run k { s with store := t } r → Run (.act e k) s r
  | decl : ValueOf op call s.params e s.store v t →
      Run k { s with store := t.bind x (some v) } r → Run (.decl x (some e) k) s r
  | uninit : Run k { s with store := s.store.bind x none } r → Run (.decl x none k) s r
  | ret : ValueOf op call s.params e s.store v t → Run (.ret e dead) s (.ret v t.world)
  | jump : Run (.jump j dead) s (.jump j s)
  | branch : Eval op s.params e s.store v t →
      Run (select (op.truth v) a b) { s with store := t } (.normal u) →
      Run k u r → Run (.branch e a b k) s r
  | leave : Eval op s.params e s.store v t →
      Run (select (op.truth v) a b) { s with store := t } r →
      (∀ u, r ≠ .normal u) → Run (.branch e a b k) s r
  | done : Eval op s.params e s.store v t → op.truth v = false →
      Run k { s with store := t } r → Run (.loop e body k) s r
  | again : Eval op s.params e s.store v t → op.truth v = true →
      Run body { s with store := t } q → (q = .normal u ∨ q = .jump .cont u) →
      Run (.loop e body k) u r → Run (.loop e body k) s r
  | brk : Eval op s.params e s.store v t → op.truth v = true →
      Run body { s with store := t } (.jump .brk u) → Run k u r → Run (.loop e body k) s r
  | marked : Eval op s.params e s.store v t → op.truth v = true →
      Run body { s with store := t } (.jump .marked u) →
      Run (.loop e body k) s (.jump .cont u)
  | leaveLoop : Eval op s.params e s.store v t → op.truth v = true →
      Run body { s with store := t } r →
      (match r with | .ret .. | .jump (.gotoLabel _) _ => True | _ => False) →
      Run (.loop e body k) s r
  | save : Eval op s.params e s.store v t →
      Run k { s with store := t, temps := s.temps ++ [v] } r → Run (.save e k) s r
  | copy : s.temps[i]? = some v → Run k { s with params := s.params.set i v } r →
      Run (.copy i k) s r

/-- A successful SIR invocation with a bound on self-call depth. -/
def Invoke (body : Code) (unit : Bool) (arity : Nat) : Nat → Call V W
  | 0 => fun _ _ _ _ => False
  | n+1 => fun ps w v w' => ps.length = arity ∧
      ∃ r, Run op (Invoke body unit arity n) body (enter ps w) r ∧
        (r = .ret v w' ∨ (unit = true ∧ ∃ s, r = .normal s ∧ s.store.world = w')) ∧
        (unit = true → v = op.unit)

/-- The TIR prologue copies the parameters in order. The loop body has
    block-local variables and staging cells, fresh at every iteration. -/
inductive Iterations (body : Code) (label : Option String) (unit : Bool) : Call V W where
  | ret : Run op (fun _ _ _ _ => False) body (enter initial w) (.ret v w') → Iterations body label unit initial w v w'
  | fall : unit = true → Run op (fun _ _ _ _ => False) body (enter initial w) (.normal s) →
      Iterations body label unit initial w op.unit s.store.world
  | next : Run op (fun _ _ _ _ => False) body (enter initial w) (.jump j s) →
      (j = .cont ∨ ∃ l, label = some l ∧ j = .gotoLabel l) →
      Iterations body label unit s.params s.store.world v w' → Iterations body label unit initial w v w'

/-- TailRecSimpTransformer.recImpl. Only the original adjacent pair can
    collapse. An uninitialized declaration cannot supply a return value. -/
def forward (x : String) (e : Rhs) (k k' : Code) : Code :=
  match k with
  | .ret (.term (.localVar y)) _ =>
    if y = x then .ret e .stop else .decl x (some e) k'
  | _ => .decl x (some e) k'

def simplify : Code → Code
  | .stop => .stop
  | .act e k => .act e (simplify k)
  | .decl x none k => .decl x none (simplify k)
  | .decl x (some e) k => forward x e k (simplify k)
  | .ret e _ => .ret e .stop
  | .jump j k => .jump j (simplify k)
  | .branch e a b k => .branch e (simplify a) (simplify b) (simplify k)
  | .loop e b k => .loop e (simplify b) (simplify k)
  | .save e k => .save e (simplify k)
  | .copy i k => .copy i (simplify k)

variable {op : Ops V W} {call : Call V W} {s : Frame V W} {c : Code} {r : Result V W}

private theorem runForward {x : String} {e : Rhs} {t : Store V W} {v : V} {k k' : Code}
    (he : ValueOf op call s.params e s.store v t)
    (hk : Run op call k { s with store := t.bind x (some v) } r)
    (ih : Run op call k' { s with store := t.bind x (some v) } r) :
    Run op call (forward x e k k') s r := by
  unfold forward
  split
  · split
    · subst_vars
      cases hk with
      | ret h =>
        cases h with
        | term h =>
          cases h with
          | read h =>
            simp [Store.bind] at h
            subst_vars
            exact Run.ret (t := t) he
    · exact .decl he ih
  · exact .decl he ih

theorem select_map (f : Code → Code) (b : Bool) (l r : Code) :
    f (select b l r) = select b (f l) (f r) := by cases b <;> rfl

theorem Run.simplify (h : Run op call c s r) : Run op call (Control.simplify c) s r := by
  induction h with
  | stop => exact .stop
  | act he _ ih => exact .act he ih
  | decl he hk ih => exact runForward he hk ih
  | uninit _ ih => exact .uninit ih
  | ret he => exact .ret he
  | jump => exact .jump
  | branch he _ _ ih ik => rw [select_map Control.simplify] at ih; exact .branch he ih ik
  | leave he _ hx ih => rw [select_map Control.simplify] at ih; exact .leave he ih hx
  | done he hf _ ik => exact .done he hf ik
  | again he ht _ hx _ ib ik => exact .again he ht ib hx ik
  | brk he ht _ _ ib ik => exact .brk he ht ib ik
  | marked he ht _ ib => exact .marked he ht ib
  | leaveLoop he ht _ hx ib => exact .leaveLoop he ht ib hx
  | save he _ ih => exact .save he ih
  | copy he _ ih => exact .copy he ih

end GenC.TailRec.Control
