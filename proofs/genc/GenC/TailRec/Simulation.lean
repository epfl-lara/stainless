/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Rewrite

namespace GenC.TailRec

variable {r : Rewrite} {b : Body} {vs : Values} {v : Value} {c : Code}

/-- Other functions may differ between the two programs. The certificate checks
    the actual function reached by the interpreter's name lookup. -/
def Contains (c : Code) (f : FunctionDef) : Prop :=
  c.functions.find? (·.name == f.name) = some f

def Ends (c : Code) (n : Nat) (e : Expr) (base : Nat) (s : Store) (v : Value) : Prop :=
  ∃ t, (eval c n e).run s = (.error (.returned v),t) ∧ Keeps base s t

def Result (op : Exec Value) (base : Nat) (s : Store) (v : Value) : Prop :=
  ∃ t, op.run s = (.ok v,t) ∧ t.locals = s.locals ∧ Keeps base s t

theorem enter {base n : Nat} {s : Store} (found : Contains c r.sir)
    (fresh : Fresh r.ps) (typed : Typed r.ps vs) (result : Fits r.result v)
    (space : base ≤ s.memory.size)
    (body : ∀ t, Good base t → Frame base t r.ps Slot.param vs →
      Ends c n (source r r.body) base t v) :
    Result (invoke c (eval c n) r.name (r.ps.map vs)) base s v := by
  have g : Good base {s with locals := []} := ⟨space, by simp⟩
  obtain ⟨gt,kt⟩ := g.install_ok Slot.param vs r.ps
  obtain ⟨u,h,k⟩ := body _ gt (install_frame g fresh.params vs)
  refine ⟨{u with locals := s.locals}, ?_,rfl, kt.trans k⟩
  exact run_invoke (f := r.sir) found (by simp [Rewrite.sir, params])
    (run_params _ typed) h result

theorem Returns.source_correct (run : Returns r b vs v) (found : Contains c r.sir)
    (fresh : Fresh r.ps) (typed : Typed r.ps vs) (result : Fits r.result v) :
    ∃ k, ∀ n ≥ k, ∀ base s, Good base s → Frame base s r.ps Slot.param vs →
      Ends c n (source r b) base s v := by
  induction run with
  | @done e vs v h =>
    refine ⟨e.depth+1, ?_⟩
    rintro (_ | n) hn base s g fr
    · omega
    exact ⟨s, run_return _ _ _ _ _ _ (h.eval_emit typed fr c (by omega)), Keeps.refl g.1⟩
  | @branch guard y no vs v flag test _ ih =>
    obtain ⟨k,ih⟩ := ih typed result
    refine ⟨max guard.depth k + 1, ?_⟩
    rintro (_ | n) hn base s g fr
    · omega
    obtain ⟨t,hr,keep⟩ := ih n (by omega) base s g fr
    refine ⟨t, ?_,keep⟩
    rw [source, run_branch _ _ _ _ _ _ _ (test.eval_emit typed fr c (by omega))]
    cases flag <;> exact hr
  | @again tmp args vs next v stage step tn _ ih =>
    obtain ⟨k,ih⟩ := ih tn result
    refine ⟨max k (bound args r.ps) + 2, ?_⟩
    rintro (_ | _ | n) hn base s g fr
    · omega
    · omega
    have argv := run_args (args := args) (next := next) (xs := r.ps) (n := n)
      (fun p hp => (step p hp).eval_emit typed fr c (bound_le (by omega) p hp))
    obtain ⟨t,h,_,keep⟩ := enter found fresh tn result g.1 (ih n (by omega) base)
    refine ⟨t, run_return _ _ _ _ _ _ ?_, keep⟩
    rw [eval]
    simp only [run_bind, argv, h]

/-- A compiled branch either returns or requests another iteration. In the
    second case the remaining loop is already justified at every larger fuel. -/
def After (r : Rewrite) (c : Code) (n : Nat) (b : Body) (base : Nat) (s : Store) (v : Value) :=
  Ends c n (target r b) base s v ∨
  ∃ t, (eval c n (target r b)).run s = (.error .cont,t) ∧ Keeps base s t ∧
    ∀ m ≥ n, Ends c m r.loop base t v

theorem After.loop {n base : Nat} {s : Store} (h : After r c (n+1) r.body base s v) :
    Ends c (n+2) r.loop base s v := by
  rcases h with ⟨t,h,k⟩ | ⟨t,h,k,more⟩
  · exact ⟨t,run_done _ _ _ _ _ _ h,k⟩
  · obtain ⟨u,hu,ku⟩ := more (n+1) (Nat.le_refl _)
    exact ⟨u,(run_again _ _ _ _ _ h).trans hu, k.trans ku⟩

theorem Returns.target_correct (run : Returns r b vs v) (c : Code)
    (fresh : Fresh r.ps) (typed : Typed r.ps vs) :
    ∃ k, ∀ n ≥ k, ∀ base s, Good base s → Frame base s r.ps Slot.reg vs →
      After r c n b base s v := by
  induction run with
  | @done e vs v h =>
    refine ⟨e.depth+1, ?_⟩
    rintro (_ | n) hn base s g fr
    · omega
    exact .inl ⟨s, run_return _ _ _ _ _ _ (h.eval_emit typed fr c (by omega)), Keeps.refl g.1⟩
  | @branch guard y no vs v flag test _ ih =>
    obtain ⟨k,ih⟩ := ih typed
    refine ⟨max guard.depth k + 1, ?_⟩
    rintro (_ | n) hn base s g fr
    · omega
    have eq : (eval c (n+1) (target r (.branch guard y no))).run s =
        (eval c n (target r (if flag then y else no))).run s := by
      rw [target, run_branch _ _ _ _ _ _ _ (test.eval_emit typed fr c (by omega))]
      cases flag <;> rfl
    rcases ih n (by omega) base s g fr with ⟨t,h,k⟩ | ⟨t,h,k,more⟩
    · exact .inl ⟨t,eq.trans h,k⟩
    · exact .inr ⟨t,eq.trans h,k,fun m hm => more m (by omega)⟩
  | @again tmp args vs next v stage step tn _ ih =>
    obtain ⟨k,ih⟩ := ih tn
    refine ⟨max k (bound args r.ps) + 3, ?_⟩
    rintro (_ | _ | _ | n) hn base s g fr
    · omega
    · omega
    · omega
    obtain ⟨t,h,gt,keep,regs⟩ := run_restart (n := n) c fresh stage g fr typed step tn (by omega)
    refine .inr ⟨t,h,keep,?_⟩
    rintro (_ | _ | m) hm
    · omega
    · omega
    exact (ih (m+1) (by omega) base t gt regs).loop


theorem compiled_call {s : Store} (found : Contains c r.tir)
    (fresh : Fresh r.ps) (typed : Typed r.ps vs) (result : Fits r.result v)
    {n : Nat}
    (loop : ∀ t, Good s.memory.size t → Frame s.memory.size t r.ps Slot.reg vs →
      Ends c (n+2) r.loop s.memory.size t v) :
    Result (invoke c (eval c (n+3)) r.name (r.ps.map vs)) s.memory.size s v := by
  have g : Good s.memory.size {s with locals := []} := ⟨Nat.le_refl _,by simp⟩
  obtain ⟨gt,kt⟩ := g.install_ok Slot.param vs r.ps
  obtain ⟨gu,ku⟩ := gt.install_ok Slot.reg vs r.ps
  have src := install_frame g fresh.params vs
  have init := declare_all (c := c) (n := n+1) (rhs := fun p => .var p.param)
    src fresh.init typed (fun p hp _ fr => (fr p hp).read (typed p hp).init c n)
  obtain ⟨w,body,keep⟩ := loop _ gu (install_frame gt fresh.regs vs)
  have h := run_block c (n+2) _ _ _ _ ((init r.loop []).trans (by rw [statements]; exact body))
  exact ⟨_,run_invoke (f := r.tir) found (by simp [Rewrite.tir, params])
    (run_params _ typed) h result, rfl, kt.trans (ku.trans keep)⟩

/-- The Scala rewrite preserves the result, caller bindings and every pre-existing
    cell. The stack depths of the call and the loop need not coincide. -/
theorem tailRecElim_correct {sir tir : Code} (before : Contains sir r.sir)
    (after : Contains tir r.tir) (fresh : Fresh r.ps)
    (typed : Typed r.ps vs) (result : Fits r.result v) (run : Returns r r.body vs v) :
    ∃ k, ∀ fuel ≥ k, ∀ s : Store,
      Result (invoke sir (eval sir fuel) r.name (r.ps.map vs)) s.memory.size s v ∧
      Result (invoke tir (eval tir fuel) r.name (r.ps.map vs)) s.memory.size s v := by
  obtain ⟨a,ha⟩ := run.source_correct before fresh typed result
  obtain ⟨b,hb⟩ := run.target_correct tir fresh typed
  refine ⟨max a b + 3, ?_⟩
  rintro (_ | _ | _ | n) h s
  · omega
  · omega
  · omega
  constructor
  · exact enter before fresh typed result (Nat.le_refl _) (ha _ (by omega) _)
  · exact compiled_call after fresh typed result
      (fun t g fr => (hb (n+1) (by omega) _ t g fr).loop)

end GenC.TailRec
