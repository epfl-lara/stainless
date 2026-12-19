/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Simulation

namespace GenC.TailRec

def Term.closed (ps : List Slot) : Term → Prop
  | .input p => p ∈ ps
  | .neg x => x.closed ps
  | .bin _ a b | .equal a b => a.closed ps ∧ b.closed ps
  | _ => True

def Body.closed (ps : List Slot) : Body → Prop
  | .done e => e.closed ps
  | .again tmp args => Staging ps tmp ∧ ∀ p ∈ ps, (args p).closed ps
  | .branch t a b => t.closed ps ∧ a.closed ps ∧ b.closed ps

/-- A failure that cannot be mistaken for a non-local return. -/
def Fault {α : Type} (m : Exec α) (s : Store) : Prop :=
  ∃ e t, m.run s = (.error e,t) ∧ ∀ v, e ≠ .returned v

variable {ps : List Slot} {vs : Values} {s : Store} {base : Nat} {c : Code}

theorem Fault.bind {α β : Type} {m : Exec α} (f : α → Exec β) (h : Fault m s) :
    Fault (m >>= f) s := by
  obtain ⟨e,t,eq,ne⟩ := h
  exact ⟨e,t,by rw [run_bind,eq],ne⟩

theorem int_cases (v : Value) (s : Store) :
    Fault (expectInt v) s ∨
      ∃ i, v = .int i ∧ XLang.GenC.fits i ∧ (expectInt v).run s = (.ok i,s) := by
  cases v with
  | int i =>
    by_cases h : XLang.GenC.fits i
    · exact .inr ⟨i,rfl,h,by simp [expectInt, h, run_pure]⟩
    · exact .inl ⟨.undefined "out of int32 range",s,by simp [expectInt,h,run_throw],by simp⟩
  | _ => exact .inl ⟨.undefined _,s,rfl,by simp⟩

theorem binary_cases (op : XLang.Core.Op) (i j : Int) :
    (∃ v, binary op i j = .ok v) ∨ (∃ e, binary op i j = .error e ∧ ∀ v, e ≠ .returned v) := by
  cases op <;> simp [binary] <;> split <;> simp

theorem invert_term {e : Term} (closed : e.closed ps) (fr : Frame base s ps Slot.param vs)
    (typed : Typed ps vs) (c : Code) (n : Nat) :
    Fault (eval c n (e.emit Slot.param)) s ∨
      ∃ v, (eval c n (e.emit Slot.param)).run s = (.ok v,s) ∧ Computes ps vs e v := by
  induction e generalizing n with
  | input p =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n => exact .inr ⟨_,(fr p closed).read (typed p closed).init c n,.input closed⟩
  | bool b =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n => exact .inr ⟨_,by rw [Term.emit, eval]; rfl,.bool⟩
  | unit =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n => exact .inr ⟨_,by rw [Term.emit, eval]; rfl,.unit⟩
  | int i =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n =>
      by_cases h : XLang.GenC.fits i
      · exact .inr ⟨_,(Computes.int h).eval_emit typed fr c (by simp [Term.depth]),.int h⟩
      · left
        rw [Term.emit,eval]
        apply Fault.bind
        exact ⟨.undefined "out of int32 range",s,by simp [expectInt,h,run_throw],by simp⟩
  | equal x y ix iy =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n =>
      rw [Term.closed] at closed
      rw [Term.emit,eval]
      rcases ix closed.1 n with fail | ⟨a,ha,ca⟩
      · exact .inl (fail.bind _)
      rcases iy closed.2 n with ⟨f,t,h,ne⟩ | ⟨b,hb,cb⟩
      · exact .inl ⟨f,t,by simp only [run_bind,ha,h],ne⟩
      cases eq : equalValue a b with
      | some q => exact .inr ⟨.bool q,by simp only [run_bind,ha,hb,eq,run_pure],.equal ca cb eq⟩
      | none => exact .inl ⟨.unsupported "equality",s,
          by simp only [run_bind,ha,hb,eq,run_throw],by simp⟩
  | neg x ix =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n =>
      rw [Term.emit,eval]
      rcases ix closed n with fail | ⟨a,ha,ca⟩
      · exact .inl (fail.bind _)
      cases a with
      | bool b => exact .inr ⟨.bool (!b),by simp only [run_bind,ha,expectBool,run_pure],.neg ca⟩
      | _ => exact .inl ⟨.undefined "expected bool",s,
          by simp only [run_bind,ha,expectBool,run_throw],by simp⟩
  | bin op x y ix iy =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n =>
      rw [Term.closed] at closed
      rw [Term.emit, eval]
      rcases ix closed.1 n with fail | ⟨a,ha,ca⟩
      · exact .inl (fail.bind _)
      rcases int_cases a s with ⟨f,t,h,ne⟩ | ⟨i,rfl,fi,hi⟩
      · exact .inl ⟨f,t,by simp only [run_bind,ha,h],ne⟩
      rcases iy closed.2 n with ⟨f,t,h,ne⟩ | ⟨b,hb,cb⟩
      · exact .inl ⟨f,t,by simp only [run_bind,ha,hi,h],ne⟩
      rcases int_cases b s with ⟨f,t,h,ne⟩ | ⟨j,rfl,fj,hj⟩
      · exact .inl ⟨f,t,by simp only [run_bind,ha,hi,hb,h],ne⟩
      rcases binary_cases op i j with ⟨v,h⟩ | ⟨f,h,ne⟩
      · exact .inr ⟨v,by simp only [run_bind, ha,hi,hb,hj,h,run_pure],.bin ca cb fi fj h⟩
      · exact .inl ⟨f,s,by simp only [run_bind,ha,hi,hb,hj,h,run_throw],ne⟩


theorem check_cases (ty : Ty) (v : Value) (s : Store) :
    Fault (checkType ty v) s ∨ Fits ty v := by
  cases ty <;> cases v
  all_goals first
    | exact .inr ⟨by simp, by simp, fun _ => rfl⟩
    | exact .inl ⟨.undefined _, s, rfl,by simp⟩
    | exact .inl ⟨.unsupported _, s, rfl,by simp⟩
    | skip
  rename_i i
  by_cases h : XLang.GenC.fits i
  · right
    refine ⟨by simp, by simp,fun t => ?_⟩
    unfold checkType expectInt
    simp only [ite_eq_left h]
    rfl
  · left
    refine ⟨.undefined "out of int32 range", s,?_,by simp⟩
    simp only [checkType,expectInt,ite_eq_right h]
    rfl

theorem bind_cases (ps : List Slot) (vs : Values) (s : Store) :
    Fault (bindParams (params ps) (ps.map vs)) s ∨ Typed ps vs := by
  induction ps generalizing s with
  | nil => exact .inr (by simp [Typed])
  | cons p ps ih =>
    simp only [params,List.map_cons,bindParams]
    rcases check_cases p.ty (vs p) s with bad | good
    · exact .inl (bad.bind _)
    rcases ih (extend s p.param (vs p)) with ⟨e,t,eq,ne⟩ | tl
    · exact .inl ⟨e,t,by simp only [run_bind,good.ok,run_declare]; exact eq,ne⟩
    · right
      intro q h
      rcases List.mem_cons.mp h with rfl | h
      · exact good
      · exact tl q h

theorem invert_args {xs : List Slot} {args : Slot → Term} (nd : (xs.map Slot.param).Nodup)
    (closed : ∀ p ∈ xs, (args p).closed ps) (fr : Frame base s ps Slot.param vs)
    (typed : Typed ps vs) (c : Code) (n : Nat) :
    let act := arguments (eval c n) (xs.map fun p => (args p).emit Slot.param)
    Fault act s ∨ ∃ next : Values, act.run s = (.ok (xs.map next),s) ∧
      ∀ p ∈ xs, Computes ps vs (args p) (next p) := by
  induction xs with
  | nil => exact .inr ⟨vs,rfl,by simp⟩
  | cons p xs ih =>
    simp only [List.map_cons, List.nodup_cons] at nd
    simp only [List.map_cons, arguments]
    rcases invert_term (closed p (by simp)) fr typed c n with bad | ⟨v,hv,cv⟩
    · exact .inl (bad.bind _)
    rcases ih nd.2 (fun q h => closed q (List.mem_cons_of_mem _ h)) with
      ⟨e,t,eq,ne⟩ | ⟨tail,ht,ct⟩
    · exact .inl ⟨e,t,by simp only [run_bind,hv,eq],ne⟩
    let next := fun q : Slot => if q.param = p.param then v else tail q
    have eq : ∀ q ∈ xs, next q = tail q := by
      intro q h
      have ne : q.param ≠ p.param := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
      simp [next,ne]
    have head : next p = v := by simp [next]
    refine .inr ⟨next,?_,?_⟩
    · simp only [run_bind,hv,ht,run_pure,head,List.map_congr_left eq]
    · intro q h
      rcases List.mem_cons.mp h with rfl | h
      · rwa [head]
      · rw [eq q h]; exact ct q h


variable {r : Rewrite}

def BodyResult (r : Rewrite) (b : Body) (vs : Values) (c : Code) (n : Nat) (s : Store) :=
  Fault (eval c n (source r b)) s ∨
  ∃ v t, (eval c n (source r b)).run s = (.error (.returned v),t) ∧ Returns r b vs v

def CallResult (r : Rewrite) (vs : Values) (c : Code) (n : Nat) (s : Store) :=
  let call := invoke c (eval c n) r.name (r.ps.map vs)
  Fault call s ∨
  ∃ v t, call.run s = (.ok v,t) ∧ Typed r.ps vs ∧ Fits r.result v ∧ Returns r r.body vs v

theorem classify_call {n : Nat} (found : Contains c r.sir) (fresh : Fresh r.ps)
    (s : Store)
    (body : ∀ t, Frame 0 t r.ps Slot.param vs → Typed r.ps vs →
      BodyResult r r.body vs c n t) : CallResult r vs c n s := by
  have g : Good 0 {s with locals := []} := ⟨by simp,by simp⟩
  have lookup : c.functions.find? (·.name == r.name) = some r.sir := found
  have arity : (r.ps.map vs).length = r.sir.params.length := by simp [Rewrite.sir, params]
  rcases bind_cases r.ps vs {s with locals := []} with ⟨e,t,eq,ne⟩ | typed
  · left
    refine ⟨e,{t with locals := s.locals},?_,ne⟩
    change (bindParams r.sir.params _).run _ = _ at eq
    simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind, eq]
  have argv := run_params {s with locals := []} typed
  change (bindParams r.sir.params _).run _ = _ at argv
  rcases body _ (install_frame g fresh.params vs) typed with ⟨e,t,eq,ne⟩ | ⟨v,t,eq,trace⟩
  · change (eval c n r.sir.body).run _ = _ at eq
    cases e with
    | returned v => exact (ne v rfl).elim
    | brk => exact .inl ⟨.undefined "loop control outside loop",{t with locals := s.locals},
        by simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
          argv,run_catch,eq,run_throw],by simp⟩
    | gotoLabel _ => exact .inl ⟨.undefined "unbound label",{t with locals := s.locals},
        by simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
          argv,run_catch,eq,run_throw],by simp⟩
    | cont => exact .inl ⟨.undefined "loop control outside loop",{t with locals := s.locals},
        by simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
          argv,run_catch,eq,run_throw],by simp⟩
    | _ =>
      left
      refine ⟨_,{t with locals := s.locals},?_,ne⟩
      simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
        argv,run_catch,eq,run_throw]
  · rcases check_cases r.result v t with ⟨e,u,err,ne⟩ | hv
    · left
      refine ⟨e,{u with locals := s.locals},?_,ne⟩
      change (eval c n r.sir.body).run _ = _ at eq
      change (checkType r.sir.result v).run t = _ at err
      simp only [invoke, lookup, arity, beq_self_eq_true, ↓reduceIte, run_scope, run_bind,
        argv,run_catch,eq,run_pure,err]
    · exact .inr ⟨v,_,run_invoke (f := r.sir) found arity argv eq hv,typed,hv,trace⟩


theorem classify_body (found : Contains c r.sir) (fresh : Fresh r.ps)
    (closed : r.body.closed r.ps) (n : Nat) (b : Body) (wf : b.closed r.ps)
    (fr : Frame 0 s r.ps Slot.param vs) (typed : Typed r.ps vs) :
    BodyResult r b vs c n s := by
  induction n using Nat.strongRecOn generalizing b s vs with
  | ind n ih =>
    cases n with
    | zero => exact .inl ⟨.exhausted,s,rfl,by simp⟩
    | succ n =>
      cases b with
      | done e =>
        rcases invert_term (e := e) wf fr typed c n with fail | ⟨v,h,cv⟩
        · left
          rw [source,eval]
          exact fail.bind _
        exact .inr ⟨v,s,run_return _ _ _ _ _ _ h,.done cv⟩
      | branch guard yes no =>
        rw [Body.closed] at wf
        rcases invert_term wf.1 fr typed c n with fail | ⟨q,hq,cq⟩
        · left
          rw [source,eval]
          exact fail.bind _
        cases q with
        | bool flag =>
          have good : (if flag then yes else no).closed r.ps := by
            split <;> first | exact wf.2.1 | exact wf.2.2
          have eq : (eval c (n+1) (source r (.branch guard yes no))).run s =
              (eval c n (source r (if flag then yes else no))).run s := by
            rw [source,run_branch _ _ _ _ _ _ _ hq]
            cases flag <;> rfl
          rcases ih n (by omega) _ good fr typed with ⟨e,t,h,ne⟩ | ⟨v,t,h,run⟩
          · exact .inl ⟨e,t,eq.trans h,ne⟩
          · exact .inr ⟨v,t,eq.trans h,.branch cq run⟩
        | _ =>
          exact .inl ⟨.undefined "expected bool",s,by
            rw [source,eval]; simp only [run_bind,hq,expectBool,run_throw],by simp⟩
      | again tmp args =>
        cases n with
        | zero => exact .inl ⟨.exhausted,s,by rw [source,eval,eval]; rfl,by simp⟩
        | succ n =>
          rw [Body.closed] at wf
          rcases invert_args fresh.params wf.2 fr typed c n with ⟨e,t,h,ne⟩ | ⟨next,h,step⟩
          · exact .inl ⟨e,t,by rw [source,eval,eval]; simp only [run_bind,h],ne⟩
          have inner := classify_call (vs := next) (n := n) found fresh s
            (fun _ f t => ih n (by omega) _ closed f t)
          rcases inner with ⟨e,t,err,ne⟩ | ⟨v,t,hv,tn,_,run⟩
          · exact .inl ⟨e,t,by rw [source,eval,eval]; simp only [run_bind,h,err],ne⟩
          · refine .inr ⟨v,t,?_,.again wf.1 step tn run⟩
            rw [source,eval,eval]
            simp only [run_bind,h,hv,run_throw]


theorem values_of_list {xs : List Value} (nd : (ps.map Slot.param).Nodup)
    (len : xs.length = ps.length) : ∃ vs : Values, ps.map vs = xs := by
  induction ps generalizing xs with
  | nil => exact ⟨fun _ => .unit,by simpa using len⟩
  | cons p ps ih =>
    simp only [List.map_cons,List.nodup_cons] at nd
    cases xs with
    | nil => simp at len
    | cons v xs =>
      obtain ⟨vs,rfl⟩ := ih nd.2 (Nat.succ.inj len)
      let next := fun q : Slot => if q.param = p.param then v else vs q
      have eq : ∀ q ∈ ps, next q = vs q := by
        intro q h
        have ne : q.param ≠ p.param := fun e => nd.1 (e ▸ List.mem_map_of_mem h)
        simp [next,ne]
      refine ⟨next,?_⟩
      rw [List.map_cons, List.map_congr_left eq]
      simp [next]

/-- Forward simulation for the executable GenC semantics. Given only a structural
    certificate and a successful source call, both programs converge to that
    result at all sufficiently large fuel bounds, preserving the caller's store. -/
theorem preserves_execution {sir tir : Code} {fn : String} {args : List Value}
    {fuel : Nat} {initial final : Store} {v : Value}
    (name : identifier fn = r.name)
    (before : Contains sir r.sir) (after : Contains tir r.tir)
    (fresh : Fresh r.ps) (closed : r.body.closed r.ps)
    (ok : execute sir fuel fn args initial = (.ok v,final)) :
    ∃ k, ∀ n ≥ k, ∀ code ∈ [sir,tir], ∃ out,
      execute code n fn args initial = (.ok v,out) ∧ out.locals = initial.locals ∧
      Keeps initial.memory.size initial out := by
  unfold execute at ok
  rw [name] at ok
  have lookup : sir.functions.find? (·.name == r.name) = some r.sir := before
  have len : args.length = r.ps.length := by
    by_cases ne : args.length = r.ps.length
    · exact ne
    have hn : (args.length == r.sir.params.length) = false := by
      simp [Rewrite.sir,params,ne]
    simp [invoke,lookup,hn,run_throw] at ok
  obtain ⟨vs,rfl⟩ := values_of_list fresh.params len
  have cl := classify_call (vs := vs) (n := fuel) before fresh initial
    (fun _ fr t => classify_body before fresh closed fuel _ closed fr t)
  rcases cl with ⟨e,t,err,_⟩ | ⟨w,t,h,typed,result,trace⟩
  · rw [ok] at err; cases err
  rw [ok] at h
  cases h
  obtain ⟨k,hk⟩ := tailRecElim_correct before after fresh typed result trace
  refine ⟨k,?_⟩
  intro n hn code mem
  unfold execute
  rw [name]
  simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl
  · exact (hk n hn initial).1
  · exact (hk n hn initial).2

end GenC.TailRec
