/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Frame

/-!
The two projections of a tail position describe the SIR/TIR pair. The Scala
implementation is core/src/main/scala/stainless/genc/ir/TailRecTransformer.scala.
Slot names are supplied by a certificate, so validity does not depend on
predicting the counters used in FreshNames.scala.
-/
namespace GenC.TailRec

inductive Term where
  | input (p : Slot)
  | int (n : Int)
  | bool (b : Bool)
  | unit
  | equal (x y : Term)
  | neg (x : Term)
  | bin (op : XLang.Core.Op) (x y : Term)

-- TailRecTransformer.replaceBindings changes only occurrences of parameters.
def Term.emit (names : Names) : Term → Expr
  | .input p => .var (names p)
  | .int n => .int n
  | .bool b => .bool b
  | .unit => .unit
  | .equal x y => .equal (x.emit names) (y.emit names)
  | .neg x => .neg (x.emit names)
  | .bin op x y => .bin op (x.emit names) (y.emit names)

inductive Body where
  | done (result : Term)
  | again (tmp : Names) (args : Slot → Term)
  | branch (guard : Term) (yes no : Body)

structure Rewrite where
  name : Id
  ps : List Slot
  result : Ty
  body : Body

def source (r : Rewrite) : Body → Expr
  | .done v => .ret (v.emit Slot.param)
  | .again _ args => .ret (.call r.name (r.ps.map fun p => (args p).emit Slot.param))
  | .branch g y n => .ite (g.emit Slot.param) (source r y) (source r n)

-- TailRecTransformer.replaceRecursiveCalls, outside a nested loop.
def target (r : Rewrite) : Body → Expr
  | .done v => .ret (v.emit Slot.reg)
  | .again tmp args =>
    .block (declarations r.ps tmp (fun p => (args p).emit Slot.reg) ++
      copies r.ps tmp ++ [.cont])
  | .branch g y n => .ite (g.emit Slot.reg) (target r y) (target r n)

def Rewrite.sir (r : Rewrite) : FunctionDef :=
  ⟨r.name, params r.ps, r.result, source r r.body⟩

-- TailRecTransformer.rewriteToALoop
def Rewrite.loop (r : Rewrite) := Expr.loop (.bool true) (target r r.body)

def Rewrite.tir (r : Rewrite) : FunctionDef :=
  ⟨r.name, params r.ps, r.result,
    .block (declarations r.ps Slot.reg (fun p => .var p.param) ++ [r.loop])⟩

/-- Defined evaluations of side-effect-free expressions. The binary rule uses
    precisely the checked arithmetic in the GenC interpreter. -/
inductive Computes (ps : List Slot) (vs : Values) : Term → Value → Prop where
  | input {p} : p ∈ ps → Computes ps vs (.input p) (vs p)
  | int {i} : XLang.GenC.fits i → Computes ps vs (.int i) (.int i)
  | bool {b} : Computes ps vs (.bool b) (.bool b)
  | unit : Computes ps vs .unit .unit
  | equal {x y a b q} : Computes ps vs x a → Computes ps vs y b →
      equalValue a b = some q → Computes ps vs (.equal x y) (.bool q)
  | neg {x b} : Computes ps vs x (.bool b) → Computes ps vs (.neg x) (.bool (!b))
  | bin {op x y i j v} : Computes ps vs x (.int i) → Computes ps vs y (.int j) →
      XLang.GenC.fits i → XLang.GenC.fits j → binary op i j = .ok v →
      Computes ps vs (.bin op x y) v

/-- A finite call derivation independent of the allocation and fuel policies.
    Each restart computes every argument in the same old environment. -/
inductive Returns (r : Rewrite) : Body → Values → Value → Prop where
  | done {e vs v} : Computes r.ps vs e v → Returns r (.done e) vs v
  | again {tmp args vs next v} : Staging r.ps tmp →
      (∀ p ∈ r.ps, Computes r.ps vs (args p) (next p)) →
      Typed r.ps next → Returns r r.body next v → Returns r (.again tmp args) vs v
  | branch {g y n vs v b} : Computes r.ps vs g (.bool b) →
      Returns r (if b then y else n) vs v → Returns r (.branch g y n) vs v

variable {ps : List Slot} {vs : Values} {e : Term} {v : Value}

/-- An expression bound depends only on its syntax. -/
def Term.depth : Term → Nat
  | .neg x => x.depth + 1
  | .bin _ x y | .equal x y => 1 + max x.depth y.depth
  | _ => 1

theorem Computes.eval_emit (h : Computes ps vs e v) (typed : Typed ps vs)
    {s : Store} {base : Nat} {ns : Names} (fr : Frame base s ps ns vs)
    (c : Code) {fuel : Nat} (enough : e.depth ≤ fuel) :
    (eval c fuel (e.emit ns)).run s = (.ok v,s) := by
  induction h generalizing fuel with
  | input hp =>
    cases fuel with
    | zero => simp [Term.depth] at enough
    | succ n => exact (fr _ hp).read (typed _ hp).init c n
  | int hi =>
    cases fuel with
    | zero => simp [Term.depth] at enough
    | succ n => simp [Term.emit, eval, expectInt, hi, run_pure]
  | bool | unit =>
    cases fuel with
    | zero => simp [Term.depth] at enough
    | succ n => simp [Term.emit, eval, run_pure]
  | equal hx hy eq ix iy =>
    simp only [Term.depth] at enough
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Term.emit, eval]
      simp only [run_bind, ix (fuel := n) (by omega), iy (fuel := n) (by omega), eq, run_pure]
  | neg hx ix =>
    simp only [Term.depth] at enough
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Term.emit, eval]
      simp only [run_bind, ix (fuel := n) (by omega), expectBool, run_pure]
  | bin hx hy hi hj eq ix iy =>
    simp only [Term.depth] at enough
    cases fuel with
    | zero => omega
    | succ n =>
      rw [Term.emit, eval]
      simp only [run_bind, ix (fuel := n) (by omega), iy (fuel := n) (by omega),
        expectInt, hi, hj, ↓reduceIte, run_pure, eq]


def bound (args : Slot → Term) : List Slot → Nat
  | [] => 0
  | p :: ps => max (args p).depth (bound args ps)

theorem bound_le {args : Slot → Term} {n : Nat} (h : bound args ps ≤ n) :
    ∀ p ∈ ps, (args p).depth ≤ n := by
  induction ps with
  | nil => simp
  | cons a as ih =>
    rw [bound, Nat.max_le] at h
    rintro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact h.1
    · exact ih h.2 p hp

theorem run_args {c : Code} {s : Store} {n : Nat} {args : Slot → Term} {next : Values}
    {xs : List Slot}
    (h : ∀ p ∈ xs, (eval c n ((args p).emit Slot.param)).run s = (.ok (next p),s)) :
    (arguments (eval c n) (xs.map fun p => (args p).emit Slot.param)).run s =
      (.ok (xs.map next),s) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have tl := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    simp only [List.map_cons, arguments, run_bind, h p (by simp), tl, run_pure]

theorem run_restart {s : Store} {base n : Nat} {r : Rewrite} {args : Slot → Term} {next : Values}
    (c : Code) (fresh : Fresh r.ps) {tmp : Names} (stage : Staging r.ps tmp) (g : Good base s)
    (fr : Frame base s r.ps Slot.reg vs) (typed : Typed r.ps vs)
    (step : ∀ p ∈ r.ps, Computes r.ps vs (args p) (next p))
    (tn : Typed r.ps next) (enough : bound args r.ps ≤ n+1) :
    ∃ t, (eval c (n+3) (target r (.again tmp args))).run s = (.error .cont,t) ∧
      Good base t ∧ Keeps base s t ∧ Frame base t r.ps Slot.reg next := by
  let u := install tmp next r.ps s
  have d := declare_all (c := c) (n := n+1) (rhs := fun p => (args p).emit Slot.reg)
    fr stage.step tn (fun p hp _ f => (step p hp).eval_emit typed f c (bound_le enough p hp))
  obtain ⟨gu,ku⟩ := g.install_ok tmp next r.ps
  have regs : Frame base u r.ps Slot.reg vs :=
    fun p hp => (fr p hp).install_ne (stage.step p hp) next
  obtain ⟨t,a,k,env,sz,done,_⟩ := copy_all c n gu fresh.regs stage.step regs
    (install_frame g stage.temps next) tn
  have keep := ku.trans k
  refine ⟨{t with locals := s.locals}, ?_, ?_, keep, ?_⟩
  · apply run_block
    have prep : ∀ xs : List Expr,
        (statements (eval c (n+2))
          (declarations r.ps tmp (fun p => (args p).emit Slot.reg) ++ xs ++ [.cont])).run s =
        (statements (eval c (n+2)) (xs ++ [.cont])).run u := by
      intro xs
      rw [List.append_assoc]
      cases xs <;> exact d _ _
    rw [prep, a .cont [], statements, eval]
    rfl
  · refine ⟨keep.1, ?_⟩
    intro x i h
    exact Nat.lt_of_lt_of_le (g.2 x i h) (sz.symm ▸ installed_size s tmp next r.ps)
  · intro p hp
    obtain ⟨i,lo,l,_,owner⟩ := fr p hp
    obtain ⟨j,_,jloc,m',_⟩ := done p hp
    rw [env, installed_lookup _ _ (stage.step p hp), l] at jloc
    cases jloc
    exact ⟨i, lo, l, m', owner⟩

end GenC.TailRec
