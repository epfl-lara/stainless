/- Copyright 2009-2026 EPFL, Lausanne -/
import GenC.TailRec.Inversion
import GenC.Project

namespace GenC.TailRec

deriving instance ReflBEq, LawfulBEq, DecidableEq for Ty
deriving instance DecidableEq for Slot
deriving instance ReflBEq, LawfulBEq for XLang.Core.Op

-- Fail closed outside the constructors emitted by source and target.
mutual
def same : Expr → Expr → Bool
  | .var x, .var y => x == y
  | .int x, .int y => x == y
  | .bool x, .bool y => x == y
  | .unit, .unit | .cont, .cont => true
  | .ret a, .ret x | .neg a, .neg x => same a x
  | .decl n t (some a), .decl m u (some b) => n == m && t == u && same a b
  | .equal a b, .equal x y | .assign a b, .assign x y | .loop a b, .loop x y => same a x && same b y
  | .bin o a b, .bin p x y => o == p && same a x && same b y
  | .ite a b c, .ite x y z => same a x && same b y && same c z
  | .block xs, .block ys => sameList xs ys
  | .call f xs, .call g ys => f == g && sameList xs ys
  | _, _ => false

def sameList : List Expr → List Expr → Bool
  | [], [] => true
  | a :: as, b :: bs => same a b && sameList as bs
  | _, _ => false
end

mutual
theorem same_sound (a b : Expr) (h : same a b) : a = b := by
  unfold same at h
  split at h <;> try simp only [Bool.and_eq_true, beq_iff_eq] at h
  all_goals first
    | contradiction
    | rfl
    | exact congrArg _ (same_sound _ _ h)
    | exact congrArg _ (sameList_sound _ _ h)
    | obtain ⟨⟨rfl,rfl⟩,e⟩ := h; rw [same_sound _ _ e]
    | obtain ⟨rfl,e⟩ := h; rw [sameList_sound _ _ e]
    | obtain ⟨e,f⟩ := h; rw [same_sound _ _ e, same_sound _ _ f]
    | obtain ⟨⟨rfl,e⟩,f⟩ := h; rw [same_sound _ _ e, same_sound _ _ f]
    | obtain ⟨⟨e,f⟩,g⟩ := h; rw [same_sound _ _ e, same_sound _ _ f, same_sound _ _ g]
    | rw [h]

theorem sameList_sound (a b : List Expr) (h : sameList a b) : a = b := by
  unfold sameList at h
  split at h
  · rfl
  · obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp h
    rw [same_sound _ _ e,sameList_sound _ _ f]
  · contradiction
end


def matchesDef (c : Code) (expected : FunctionDef) : Bool :=
  match c.functions.find? (·.name == expected.name) with
  | none => false
  | some f =>
    f.name == expected.name && f.params == expected.params && f.result == expected.result &&
      same f.body expected.body

theorem matchesDef_sound {c : Code} {f : FunctionDef} (ok : matchesDef c f) : Contains c f := by
  unfold matchesDef at ok
  unfold Contains
  split at ok
  · contradiction
  · rename_i actual lookup
    simp only [Bool.and_eq_true,beq_iff_eq] at ok
    obtain ⟨⟨⟨hn,hp⟩,hr⟩,hb⟩ := ok
    have eq := same_sound _ _ hb
    have he : actual = f := by cases actual; cases f; simp_all
    exact lookup.trans (congrArg some he)

/-- Check lexical prerequisites independently of a particular execution. -/
def fresh (ps : List Slot) := decide (
  (ps.map Slot.param).Nodup ∧ (ps.map Slot.reg).Nodup ∧
  (∀ p ∈ ps, p.param ∉ ps.map Slot.reg))

theorem fresh_sound {ps : List Slot} (h : fresh ps) : Fresh ps := by
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  exact ⟨a,b,c⟩

def boundVars (ps : List Slot) : Term → Bool
  | .input p => decide (p ∈ ps)
  | .neg x => boundVars ps x
  | .bin _ x y | .equal x y => boundVars ps x && boundVars ps y
  | _ => true

theorem boundVars_sound {ps : List Slot} {e : Term} (h : boundVars ps e) : e.closed ps := by
  induction e <;> simp_all [boundVars, Term.closed]

def closedBody (ps : List Slot) : Body → Bool
  | .done e => boundVars ps e
  | .again tmp args =>
    decide ((ps.map tmp).Nodup ∧ ∀ p ∈ ps, p.reg ∉ ps.map tmp) &&
    ps.all fun p => boundVars ps (args p)
  | .branch g y n => boundVars ps g && closedBody ps y && closedBody ps n

theorem closedBody_sound {ps : List Slot} {b : Body} (h : closedBody ps b) : b.closed ps := by
  induction b with
  | done => exact boundVars_sound h
  | again =>
    simp only [closedBody,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨⟨h.1.1,h.1.2⟩,fun p hp => boundVars_sound (h.2 p hp)⟩
  | branch _ _ _ iy ineg =>
    simp only [closedBody,Bool.and_eq_true] at h
    exact ⟨boundVars_sound h.1.1,iy h.1.2,ineg h.2⟩

/-- Compare actual projected functions, including all temporary initializers,
    copy order, call arity and control flow. No execution tests enter the check. -/
def check (r : Rewrite) (sir tir : Code) : Bool :=
  fresh r.ps && closedBody r.ps r.body && matchesDef sir r.sir && matchesDef tir r.tir

theorem check_sound {r : Rewrite} {sir tir : Code} {fn : String} {args : List Value}
    {fuel : Nat} {initial final : Store} {v : Value}
    (name : identifier fn = r.name) (cert : check r sir tir)
    (ok : execute sir fuel fn args initial = (.ok v,final)) :
    ∃ k, ∀ n ≥ k, ∃ out, execute tir n fn args initial = (.ok v,out) ∧
      out.locals = initial.locals ∧ Keeps initial.memory.size initial out := by
  simp only [check,Bool.and_eq_true] at cert
  obtain ⟨⟨⟨hf,hc⟩,hs⟩,ht⟩ := cert
  obtain ⟨k,sim⟩ := preserves_execution name (matchesDef_sound hs) (matchesDef_sound ht)
    (fresh_sound hf) (closedBody_sound hc) ok
  exact ⟨k,fun n hn => sim n hn tir (by simp)⟩

def snapshot (stage : Stage) (text : String) : Except String Code := do
  let p ← read text
  unless p.stage == stage do throw "wrong GenC phase"
  project p


/- Certificate discovery is untrusted. In particular, zip and lookup here
   cannot hide a missing argument, since check compares the entire bodies. -/
private def recoverTerm (ps : List Slot) : Expr → Option Term
  | .var x => return .input (← ps.find? (·.param == x))
  | .int n => some (.int n)
  | .bool b => some (.bool b)
  | .unit => some .unit
  | .neg x => return .neg (← recoverTerm ps x)
  | .equal a b => return .equal (← recoverTerm ps a) (← recoverTerm ps b)
  | .bin op l r => return .bin op (← recoverTerm ps l) (← recoverTerm ps r)
  | _ => none

private def recoverBody (ps : List Slot) : Expr → Expr → Option Body
  | .ite g a b, .ite _ x y =>
    return .branch (← recoverTerm ps g) (← recoverBody ps a x) (← recoverBody ps b y)
  | .ret (.call _ args), .block stmts => do
    let tmps ← (stmts.take ps.length).mapM fun
      | .decl id _ _ => some id
      | _ => none
    let ids := ps.map Slot.param
    let actuals := ids.zip (← args.mapM (recoverTerm ps))
    let staged := ids.zip tmps
    return .again (fun p => (staged.lookup p.param).getD [])
      (fun p => (actuals.lookup p.param).getD .unit)
  | .ret e, _ => return .done (← recoverTerm ps e)
  | _, _ => none

def discover (name : Id) (sir tir : Code) : Option Rewrite := do
  let f ← sir.functions.find? (·.name == name)
  let g ← tir.functions.find? (·.name == name)
  let .block stmts := g.body | none
  let some (.loop _ body) := stmts.getLast? | none
  let ps ← (f.params.zip stmts).mapM fun
    | ((x,t), .decl y _ _) => some (Slot.mk x y t)
    | _ => none
  return ⟨name,ps,f.result,← recoverBody ps f.body body⟩

def validateCall (fn : String) (sir tir : Code) : Bool :=
  match discover (identifier fn) sir tir with
  | none => false
  | some r => identifier fn == r.name && check r sir tir

theorem validateCall_sound {sir tir : Code} {fn : String} {args : List Value}
    {fuel : Nat} {initial final : Store} {v : Value}
    (cert : validateCall fn sir tir)
    (ok : execute sir fuel fn args initial = (.ok v,final)) :
    ∃ k, ∀ n ≥ k, ∃ out, execute tir n fn args initial = (.ok v,out) ∧
      out.locals = initial.locals ∧ Keeps initial.memory.size initial out := by
  unfold validateCall at cert
  split at cert
  · contradiction
  · simp only [Bool.and_eq_true,beq_iff_eq] at cert
    exact check_sound cert.1 cert.2 ok

def checkSnapshots (fn before after : String) : Except String Unit := do
  let sir ← snapshot .structInlining before
  let tir ← snapshot .tailRecElim after
  unless validateCall fn sir tir do throw s!"unsupported or invalid tail recursion rewrite for {fn}"


/-- The same check used by the command line tool, including the two phase tags. -/
theorem checkSnapshots_sound {src dst fn : String} {sir tir : Code} {args : List Value}
    {fuel : Nat} {initial final : Store} {v : Value}
    (before : snapshot .structInlining src = .ok sir)
    (after : snapshot .tailRecElim dst = .ok tir)
    (cert : checkSnapshots fn src dst = .ok ())
    (ok : execute sir fuel fn args initial = (.ok v,final)) :
    ∃ k, ∀ n ≥ k, ∃ out, execute tir n fn args initial = (.ok v,out) ∧
      out.locals = initial.locals ∧ Keeps initial.memory.size initial out := by
  apply validateCall_sound _ ok
  cases h : validateCall fn sir tir with
  | true => rfl
  | false =>
    simp [checkSnapshots, before, after, h, bind, Except.bind, throw, throwThe,
      MonadExceptOf.throw] at cert

end GenC.TailRec
