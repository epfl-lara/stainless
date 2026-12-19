/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Control

namespace GenC.TailRec.Control

/-- The staging sequence in TailRecTransformer.replaceRecursiveCalls. -/
def copies (i : Nat) : Nat → Code → Code
  | 0, k => k
  | n+1, k => .copy i (copies (i+1) n k)

def saves : List Term → Code → Code
  | [], k => k
  | e :: es, k => .save e (saves es k)

def resume (j : Jump) (es : List Term) : Code :=
  saves es (copies 0 es.length (.jump j .stop))

variable {V W : Type} {op : Ops V W} {call : Call V W} {r : Result V W}

theorem runCopies {old vs : List V} (pre : List V) (len : old.length = vs.length)
    (t : Store V W) (j : Jump) :
    Run op call (copies pre.length vs.length (.jump j .stop)) ⟨pre ++ old, t, pre ++ vs⟩
      (.jump j ⟨pre ++ vs, t, pre ++ vs⟩) := by
  induction vs generalizing pre old with
  | nil =>
    simp at len
    subst old
    exact .jump
  | cons v vs ih =>
    cases old with
    | nil => simp at len
    | cons a old =>
      simp at len
      apply Run.copy (v := v)
      · simp
      · simpa [List.set_append_right, List.append_assoc] using ih (pre ++ [v]) len

theorem Args.stage {ps vs : List V} {es : List Term} {s t : Store V W}
    (h : Args op ps es s vs t) (pre : List V) {k : Code}
    (hk : Run op call k ⟨ps, t, pre ++ vs⟩ r) :
    Run op call (saves es k) ⟨ps, s, pre⟩ r := by
  induction h generalizing pre with
  | nil => simpa [saves] using hk
  | cons he _ ih => exact .save he (ih (pre ++ [_]) (by simpa using hk))

theorem Args.length {ps vs : List V} {es : List Term} {s t : Store V W}
    (h : Args op ps es s vs t) : es.length = vs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

theorem Args.resume {s : Frame V W} {vs : List V} {es : List Term} {t : Store V W}
    (h : Args op s.params es s.store vs t) (empty : s.temps = []) (len : s.params.length = vs.length)
    (j : Jump) : Run op call (Control.resume j es) s (.jump j ⟨vs, t, vs⟩) := by
  have size := h.length
  unfold Control.resume
  rw [size]
  cases s
  simp only at empty
  subst_vars
  exact h.stage [] (runCopies [] len t j)

/-- A discarded recursive result is admissible only at the end of a Unit body.
    A loop's body is never in this position. -/
def eligible (last : Bool) : Code → Bool
  | .stop | .ret .. => true
  | .act (.self _) k => last && k == .stop
  | .act (.term _) k | .decl _ none k | .decl _ (some (.term _)) k => eligible last k
  | .branch _ a b k =>
      let tail := last && k == .stop
      eligible tail a && eligible tail b && eligible last k
  | .loop _ b k => eligible false b && eligible last k
  | .jump .cont _ | .jump .brk _ => true
  | _ => false

/-- Break to a flag test across one intervening loop. Across two or
    more loops the labelled jump goes directly to the outer header. -/
def nested (label : String) : Jump → Jump
  | .cont => .marked
  | _ => .gotoLabel label

/-- Direct self calls become staged updates. Only a restart inside another
    loop needs a non-local jump. The validator checks the label at its binder. -/
def lower (label : String) (j : Jump) : Code → Code
  | .stop => .stop
  | .ret (.self es) _ | .act (.self es) _ => resume j es
  | .ret e k => .ret e k
  | .act e k => .act e (lower label j k)
  | .decl x e k => .decl x e (lower label j k)
  | .branch e a b k => .branch e (lower label j a) (lower label j b) (lower label j k)
  | .loop e b k => .loop e (lower label (nested label j) b) (lower label j k)
  | .jump d k => .jump d (lower label j k)
  | c => c

/-- All successful self calls have the same arity and Unit calls return Unit. -/
structure Signature (op : Ops V W) (call : Call V W) (arity : Nat) (unit : Bool) : Prop where
  size : ∀ {ps w v t}, call ps w v t → ps.length = arity
  returns : ∀ {ps w v t}, call ps w v t → unit = true → v = op.unit

def Ready (arity : Nat) (s : Frame V W) := s.temps = [] ∧ s.params.length = arity

def Restart (label : String) (j d : Jump) := d = j ∨ d = .gotoLabel label

inductive Follows (call : Call V W) (n : Nat) (label : String) (j : Jump) (last : Bool) :
    Result V W → Result V W → Prop where
  | normal : Ready n s → Follows call n label j last (.normal s) (.normal s)
  | ret : Follows call n label j last (.ret v w) (.ret v w)
  | jump : Ready n s → Follows call n label j last (.jump d s) (.jump d s)
  | explicit : Restart label j d → call t.params t.store.world v w →
      Follows call n label j last (.ret v w) (.jump d t)
  | implicit : last = true → Restart label j d → call t.params t.store.world v s.store.world →
      Follows call n label j last (.normal s) (.jump d t)

abbrev NoCall (V W : Type) : Call V W := fun _ _ _ _ => False

theorem Run.lower {s : Frame V W} {c : Code} {n : Nat} {unit : Bool}
    (h : Run op call c s r) (sig : Signature op call n unit) (label : String)
    (j : Jump) (last : Bool) (ok : eligible last c = true) (ready : Ready n s) :
    ∃ q, Run op (NoCall V W) (Control.lower label j c) s q ∧ Follows call n label j last r q := by
  induction h generalizing j last with
  | stop => exact ⟨_, .stop, .normal ready⟩
  | act he hk ih =>
    cases he with
    | term he =>
      obtain ⟨q, hq, rel⟩ := ih j last ok ready
      exact ⟨q, .act (.term he) hq, rel⟩
    | self ha hc =>
      simp [eligible] at ok
      obtain ⟨hl, rfl⟩ := ok
      cases hk
      exact ⟨_, ha.resume ready.1 (ready.2.trans (sig.size hc).symm) j,
        .implicit hl (.inl rfl) hc⟩
  | decl he _ ih =>
    cases he with
    | term he =>
      obtain ⟨q, hq, rel⟩ := ih j last ok ready
      exact ⟨q, .decl (.term he) hq, rel⟩
    | self => cases ok
  | uninit _ ih =>
    obtain ⟨q, hq, rel⟩ := ih j last ok ready
    exact ⟨q, .uninit hq, rel⟩
  | ret he =>
    cases he with
    | term he => exact ⟨_, .ret (.term he), .ret⟩
    | self ha hc =>
      exact ⟨_, ha.resume ready.1 (ready.2.trans (sig.size hc).symm) j,
        .explicit (.inl rfl) hc⟩
  | jump => exact ⟨_, .jump, .jump ready⟩
  | @branch e v t a b s u k r he _ hk ih ik =>
    simp only [eligible, Bool.and_eq_true] at ok
    have sel : eligible (last && k == .stop) (select (op.truth v) a b) = true := by
      cases op.truth v
      · exact ok.1.2
      · exact ok.1.1
    obtain ⟨q, hq, rel⟩ := ih j _ sel ready
    rw [select_map (Control.lower label j)] at hq
    cases rel with
    | normal hu =>
      obtain ⟨z, hz, rel⟩ := ik j last ok.2 hu
      exact ⟨z, .branch he hq hz, rel⟩
    | implicit hl hj hc =>
      simp at hl
      obtain ⟨hl, rfl⟩ := hl
      cases hk
      exact ⟨_, .leave he hq (by simp), .implicit hl hj hc⟩
  | @leave e v t a b s r k he _ hx ih =>
    simp only [eligible, Bool.and_eq_true] at ok
    have sel : eligible (last && k == .stop) (select (op.truth v) a b) = true := by
      cases op.truth v
      · exact ok.1.2
      · exact ok.1.1
    obtain ⟨q, hq, rel⟩ := ih j _ sel ready
    rw [select_map (Control.lower label j)] at hq
    cases rel with
    | ret => exact ⟨_, .leave he hq (by simp), .ret⟩
    | jump hu => exact ⟨_, .leave he hq (by simp), .jump hu⟩
    | explicit hj hc => exact ⟨_, .leave he hq (by simp), .explicit hj hc⟩
    | normal | implicit => exact False.elim (hx _ rfl)
  | done he hf _ ik =>
    simp only [eligible, Bool.and_eq_true] at ok
    obtain ⟨q, hq, rel⟩ := ik j last ok.2 ready
    exact ⟨q, .done he hf hq, rel⟩
  | again he ht _ hx _ ib ik =>
    have ob := (Bool.and_eq_true _ _ |>.mp ok).1
    obtain ⟨q, hq, rel⟩ := ib (nested label j) false ob ready
    rcases hx with rfl | rfl
    · cases rel with
      | normal hu =>
        obtain ⟨z, hz, rel⟩ := ik j last ok hu
        exact ⟨z, .again he ht hq (.inl rfl) hz, rel⟩
      | implicit hf => contradiction
    · cases rel with
      | jump hu =>
        obtain ⟨z, hz, rel⟩ := ik j last ok hu
        exact ⟨z, .again he ht hq (.inr rfl) hz, rel⟩
  | brk he ht _ _ ib ik =>
    simp only [eligible, Bool.and_eq_true] at ok
    obtain ⟨q, hq, rel⟩ := ib (nested label j) false ok.1 ready
    cases rel with
    | jump hu =>
      obtain ⟨z, hz, rel⟩ := ik j last ok.2 hu
      exact ⟨z, .brk he ht hq hz, rel⟩
  | marked he ht _ ib =>
    simp only [eligible, Bool.and_eq_true] at ok
    obtain ⟨q, hq, rel⟩ := ib (nested label j) false ok.1 ready
    cases rel with
    | jump hu => exact ⟨_, .marked he ht hq, .jump hu⟩
  | leaveLoop he ht _ hx ib =>
    simp only [eligible, Bool.and_eq_true] at ok
    obtain ⟨q, hq, rel⟩ := ib (nested label j) false ok.1 ready
    cases rel with
    | ret => exact ⟨_, .leaveLoop he ht hq hx, .ret⟩
    | jump hu => exact ⟨_, .leaveLoop he ht hq hx, .jump hu⟩
    | explicit hj hc =>
      rcases hj with rfl | rfl
      · cases j with
        | cont => exact ⟨_, .marked he ht hq, .explicit (.inl rfl) hc⟩
        | _ => exact ⟨_, .leaveLoop he ht hq trivial, .explicit (.inr rfl) hc⟩
      · exact ⟨_, .leaveLoop he ht hq trivial, .explicit (.inr rfl) hc⟩
    | normal | implicit => contradiction
  | save | copy => cases ok

end GenC.TailRec.Control
