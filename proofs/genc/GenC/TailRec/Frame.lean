/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Rules

namespace GenC.TailRec

/-- Scala TailRecTransformer.rewriteToALoop and replaceRecursiveCalls.
    Each parameter gets a mutable copy. Each call site then gets its own temporaries. -/
structure Slot where
  param : Id
  reg : Id
  ty : Ty
  deriving Repr

abbrev Names := Slot → Id
abbrev Values := Slot → Value

structure Fresh (ps : List Slot) : Prop where
  params : (ps.map Slot.param).Nodup
  regs : (ps.map Slot.reg).Nodup
  init : ∀ p ∈ ps, p.param ∉ ps.map Slot.reg

structure Staging (ps : List Slot) (tmp : Names) : Prop where
  temps : (ps.map tmp).Nodup
  step : ∀ p ∈ ps, p.reg ∉ ps.map tmp

def Typed (ps : List Slot) (vs : Values) : Prop := ∀ p ∈ ps, Fits p.ty (vs p)

/-- A local is backed by a private cell beyond the caller's original memory. -/
def Local (base : Nat) (s : Store) (x : Id) (v : Value) : Prop :=
  ∃ i, base ≤ i ∧ s.locals.lookup x = some i ∧ s.memory[i]? = some v ∧
    ∀ y, s.locals.lookup y = some i → y = x

def Frame (base : Nat) (s : Store) (ps : List Slot) (names : Names) (vs : Values) : Prop :=
  ∀ p ∈ ps, Local base s (names p) (vs p)

def Good (base : Nat) (s : Store) : Prop :=
  base ≤ s.memory.size ∧ ∀ x i, s.locals.lookup x = some i → i < s.memory.size

def Keeps (base : Nat) (s t : Store) : Prop :=
  base ≤ t.memory.size ∧ ∀ i < base, t.memory[i]? = s.memory[i]?

variable {base : Nat} {s t u : Store} {x y : Id} {v w : Value} {ps : List Slot}
  {names : Names} {vs : Values}

theorem Keeps.refl (h : base ≤ s.memory.size) : Keeps base s s := ⟨h, fun _ _ => rfl⟩

theorem Keeps.trans (a : Keeps base s t) (b : Keeps base t u) : Keeps base s u :=
  ⟨b.1, fun i hi => (b.2 i hi).trans (a.2 i hi)⟩

theorem extend_keeps (h : base ≤ s.memory.size) (x : Id) (v : Value) :
    Keeps base s (extend s x v) := by
  refine ⟨by simp [extend]; omega, ?_⟩
  intro i hi
  simp [extend, Array.getElem?_push, show i ≠ s.memory.size by omega]

theorem Good.extend (h : Good base s) (x : Id) (v : Value) :
    Good base (TailRec.extend s x v) := by
  refine ⟨(extend_keeps h.1 x v).1, ?_⟩
  intro y i l
  by_cases e : y = x
  · subst y; simp [TailRec.extend] at l; simp [TailRec.extend, ← l]
  · simp [TailRec.extend, List.lookup_cons, beq_eq_false_iff_ne.mpr e] at l
    simpa [TailRec.extend] using Nat.lt_succ_of_lt (h.2 y i l)

theorem extend_here (h : Good base s) (x : Id) (v : Value) :
    Local base (extend s x v) x v := by
  refine ⟨s.memory.size, h.1, by simp [extend], by simp [extend], ?_⟩
  intro y hy
  by_cases e : y = x
  · exact e
  · simp [extend, List.lookup_cons, beq_eq_false_iff_ne.mpr e] at hy
    exact (Nat.lt_irrefl _ (h.2 _ _ hy)).elim

theorem Local.extend_ne (a : Local base s x v) (ne : x ≠ y) (w : Value) :
    Local base (extend s y w) x v := by
  obtain ⟨i, hi, l, m, uniq⟩ := a
  obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp m
  refine ⟨i, hi, by simp [extend, List.lookup_cons, beq_eq_false_iff_ne.mpr ne, l], ?_, ?_⟩
  · simp [extend, Array.getElem?_push, Nat.ne_of_lt lt, m]
  · intro z hz
    by_cases e : z = y
    · subst z; simp [extend, Nat.ne_of_gt lt] at hz
    · apply uniq z
      simpa [extend, List.lookup_cons, beq_eq_false_iff_ne.mpr e] using hz

theorem Local.read (a : Local base s x v) (init : v ≠ .uninitialized) (c : Code) (n : Nat) :
    (eval c (n+1) (.var x)).run s = (.ok v,s) := by
  obtain ⟨_, _, l, m, _⟩ := a
  rw [eval]
  simp only [address, run_bind, run_get, l, run_pure]
  cases v <;> first | contradiction | simp [load, ExceptT.run, ExceptT.mk, m]


/-- Execute a prefix of statements with a nonempty continuation. -/
def Prefix (ev : Eval) (xs : List Expr) (s t : Store) : Prop :=
  ∀ hd tail, (statements ev (xs ++ hd :: tail)).run s =
    (statements ev (hd :: tail)).run t

theorem Prefix.cons {ev : Eval} {xs : List Expr} {e : Expr}
    (h : (ev e).run s = (.ok .unit,t)) (k : Prefix ev xs t u) :
    Prefix ev (e :: xs) s u := by
  intro hd tail
  rw [List.cons_append, ← k hd tail]
  cases xs <;> exact run_seq _ _ _ _ _ _ h

def install (names : Names) (vs : Values) : List Slot → Store → Store
  | [], s => s
  | p :: ps, s => install names vs ps (extend s (names p) (vs p))

theorem Good.install_ok (g : Good base s) (ns : Names) (vs : Values) (ps : List Slot) :
    Good base (install ns vs ps s) ∧ Keeps base s (install ns vs ps s) := by
  induction ps generalizing s with
  | nil => exact ⟨g, Keeps.refl g.1⟩
  | cons p ps ih =>
    obtain ⟨g',k⟩ := ih (g.extend (ns p) (vs p))
    exact ⟨g', (extend_keeps g.1 _ _).trans k⟩

theorem Local.install_ne (a : Local base s x v) (ne : x ∉ ps.map names) (vs : Values) :
    Local base (install names vs ps s) x v := by
  induction ps generalizing s with
  | nil => exact a
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at ne
    exact ih (a.extend_ne ne.1 _) ne.2

theorem install_frame (g : Good base s) (fresh : (ps.map names).Nodup) (vs : Values) :
    Frame base (install names vs ps s) ps names vs := by
  induction ps generalizing s with
  | nil => intro p hp; contradiction
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at fresh
    intro q hq
    rcases List.mem_cons.mp hq with rfl | h
    · exact (extend_here g _ _).install_ne fresh.1 vs
    · exact ih (g.extend _ _) fresh.2 q h

def params (ps : List Slot) := ps.map fun p => (p.param,p.ty)

theorem run_params (s : Store) (typed : Typed ps vs) :
    (bindParams (params ps) (ps.map vs)).run s =
    (.ok (),install Slot.param vs ps s) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    have ok := typed p (by simp)
    have tl : Typed ps vs := fun q h => typed q (List.mem_cons_of_mem _ h)
    simp only [params, List.map_cons, bindParams, run_bind, ok.ok, run_declare, install]
    exact ih _ tl

def declarations (ps : List Slot) (dst : Names) (rhs : Slot → Expr) :=
  ps.map fun p => Expr.decl (dst p) p.ty (some (rhs p))

theorem declare_all {c : Code} {n : Nat} {src dst : Names} {old : Values}
    {all : List Slot} {rhs : Slot → Expr}
    (fr : Frame base s all src old) (disj : ∀ p ∈ all, src p ∉ ps.map dst)
    (typed : Typed ps vs)
    (ready : ∀ p ∈ ps, ∀ t, Frame base t all src old →
      (eval c n (rhs p)).run t = (.ok (vs p),t)) :
    Prefix (eval c (n+1)) (declarations ps dst rhs) s (install dst vs ps s) := by
  induction ps generalizing s with
  | nil => intro hd tl; rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at disj
    refine Prefix.cons (run_decl _ _ _ _ _ _ _ (typed p (by simp)) (ready p (by simp) s fr)) ?_
    exact ih (fun q h => (fr q h).extend_ne (disj q h).1 _)
      (fun q h => (disj q h).2)
      (fun q h => typed q (List.mem_cons_of_mem _ h))
      (fun q h => ready q (List.mem_cons_of_mem _ h))


def copies (ps : List Slot) (tmp : Names) :=
  ps.map fun p => Expr.assign (.var p.reg) (.var (tmp p))

/-- All right hand sides have already been saved. No subsequent write can change
    a staged value, even for permutations such as f(x,y) calling f(y,x). -/
theorem copy_all (c : Code) (n : Nat) {tmp : Names} {old next : Values}
    (g : Good base s) (fresh : (ps.map Slot.reg).Nodup)
    (disj : ∀ p ∈ ps, p.reg ∉ ps.map tmp)
    (regs : Frame base s ps Slot.reg old) (temps : Frame base s ps tmp next)
    (typed : Typed ps next) :
    ∃ t, Prefix (eval c (n+2)) (copies ps tmp) s t ∧ Keeps base s t ∧ t.locals = s.locals ∧ t.memory.size = s.memory.size ∧
      Frame base t ps Slot.reg next ∧
      ∀ x v, x ∉ ps.map Slot.reg → Local base s x v → Local base t x v := by
  induction ps generalizing s with
  | nil =>
    exact ⟨s, fun _ _ => rfl, Keeps.refl g.1, rfl, rfl, fun _ h => False.elim (by cases h),
      fun _ _ _ h => h⟩
  | cons p ps ih =>
    simp only [List.map_cons, List.nodup_cons] at fresh
    simp only [List.map_cons, List.mem_cons, not_or] at disj
    obtain ⟨i, lo, l, m, uniq⟩ := regs p (by simp)
    obtain ⟨hi, _⟩ := Array.getElem?_eq_some_iff.mp m
    let u := {s with memory := s.memory.set i (next p)}
    have step : (eval c (n+2) (.assign (.var p.reg) (.var (tmp p)))).run s = (.ok .unit,u) := by
      have read := (temps p (by simp)).read (typed p (by simp)).init c n
      rw [eval]
      simp only [address, run_bind, run_get, l, run_pure, read]
      simp [store, ExceptT.run, ExceptT.mk, hi, u]
    have same : ∀ x v, x ≠ p.reg → Local base s x v → Local base u x v := by
      rintro x v ne ⟨j, hj, lj, mj, own⟩
      have diff : i ≠ j := fun e => ne (uniq x (e.symm ▸ lj))
      exact ⟨j,hj,lj,by simp [u, diff, mj],own⟩
    have new : Local base u p.reg (next p) :=
      ⟨i,lo,l,by simp [u],uniq⟩
    have good : Good base u := by simpa [Good, u] using g
    have keeps : Keeps base s u := by
      refine ⟨good.1, fun j hj => ?_⟩
      simp [u, show i ≠ j by omega]
    have rest : Frame base u ps Slot.reg old := by
      intro q h
      apply same _ _ _ (regs q (List.mem_cons_of_mem _ h))
      exact fun eq => fresh.1 (eq ▸ List.mem_map_of_mem h)
    have saved : Frame base u ps tmp next := by
      intro q h
      apply same _ _ _ (temps q (List.mem_cons_of_mem _ h))
      exact fun eq => (disj p (by simp)).2 (eq ▸ List.mem_map_of_mem h)
    obtain ⟨t, actions, stable, env, sz, done, other⟩ :=
      ih good fresh.2 (fun q h => (disj q (Or.inr h)).2) rest saved
        (fun q h => typed q (List.mem_cons_of_mem _ h))
    refine ⟨t, Prefix.cons step actions, keeps.trans stable, env, by simpa [u] using sz, ?_, ?_⟩
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact other _ _ fresh.1 new
      · exact done q h
    · intro x v ne loc
      simp only [List.map_cons, List.mem_cons, not_or] at ne
      exact other _ _ ne.2 (same _ _ ne.1 loc)

theorem installed_size (s : Store) (ns : Names) (vs : Values) (ps : List Slot) :
    s.memory.size ≤ (install ns vs ps s).memory.size := by
  induction ps generalizing s with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    exact Nat.le_trans (by simp [extend]) (ih (extend s (ns p) (vs p)))

theorem installed_lookup (s : Store) (vs : Values) (h : x ∉ ps.map names) :
    (install names vs ps s).locals.lookup x = s.locals.lookup x := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [install, ih _ h.2]
    simp [extend, List.lookup_cons, beq_eq_false_iff_ne.mpr h.1]

end GenC.TailRec
