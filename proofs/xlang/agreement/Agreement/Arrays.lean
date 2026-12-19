/- Copyright 2009-2026 EPFL, Lausanne -/
import XLang.Interpreter.Heap
import Agreement.Core

namespace XLang.Runtime
open Stainless

/-!
Array operations compare the contents of a source location with the
functional array of the final semantics. Keep the element relation explicit
so that this argument works under a change of element representation.
-/

inductive Pointwise (R : α → β → Prop) : List α → List β → Prop where
  | nil : Pointwise R [] []
  | cons {x y xs ys} : R x y → Pointwise R xs ys → Pointwise R (x :: xs) (y :: ys)

mutual
inductive Represents : Value → Semantics.Value → Prop where
  | int (i) : Represents (.int i) (.IntV i)
  | bool (b) : Represents (.bool b) (.BoolV b)
  | unit : Represents .unit .UnitV
  | char (c) : Represents (.char c) (.CharV c)
  | string (cs) : Represents (.str cs) (.StringV cs)
  | bv (s w n) : Represents (bitvector s w n) (Semantics.bv s w n)
  | tuple {xs ys} : Pointwise Represents xs ys → Represents (.tuple xs) (.TupleV ys)
  | data {xs ys} (id tps) : Pointwise Represents xs ys → Represents (.data id xs) (.ADTV id tps ys)
  | array {xs ys} : Pointwise Represents xs ys → Represents (.array xs) (.ArrayV ys)
  | set {xs ys} (ty) : Pointwise Represents xs ys → Represents (.set xs) (.SetV ty ys)

  | bag {xs ys} (ty) : Pointwise BagPair xs ys → Represents (.bag xs) (.BagV ty ys)
  | map {xs ys d e} (kt vt) : Pointwise MapPair xs ys →
      Represents d e → Represents (.map xs d) (.MapV kt vt ys e)
  | closure {raw body} (params : List Semantics.Param) (env : Core.Env) :
      Core.project raw.depth raw = .ok body →
      Represents (.closure (Semantics.param_ids params) raw (env.map fun (x,v) => (x, primitive v)))
        (.ClosureV params (Core.Agreement.expr body) (Core.Agreement.environment env))

inductive BagPair : (Value × Int) → Semantics.BagEntry → Prop where
  | entry {x y} (n) : Represents x y → BagPair (x,n) (.BagEntry y n)

inductive MapPair : (Value × Value) → Semantics.MapEntry → Prop where
  | entry {k k' v v'} : Represents k k' → Represents v v' → MapPair (k,v) (.MapEntry k' v')
end

variable {R : Value → Semantics.Value → Prop} {xs : List Value} {ys : List Semantics.Value}

theorem Pointwise.length_eq (h : Pointwise R xs ys) :
    Semantics.values_length ys = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => rw [Semantics.values_length, ih, List.length_cons]; omega

theorem Pointwise.get_eq (h : Pointwise R xs ys) (i : Nat) :
    match xs[i]?, Semantics.array_get ys i with
    | some x, .Ok y => R x y
    | none, .Stuck => True
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp [Semantics.array_get]
  | cons xy _ ih =>
    cases i with
    | zero => exact xy
    | succ i =>
      have nz : (↑(i+1) : Int) ≠ 0 := by omega
      have sub : (↑(i+1) : Int) - 1 = i := by omega
      rw [List.getElem?_cons_succ, Semantics.array_get, dite_eq_right nz, sub]
      exact ih i

theorem Pointwise.set_eq (h : Pointwise R xs ys) {x y} (xy : R x y) (i : Nat) :
    match xs[i]?, Semantics.array_set ys i y with
    | some _, .Ok zs => Pointwise R (xs.set i x) zs
    | none, .Stuck => True
    | _, _ => False := by
  induction h generalizing i with
  | nil => simp [Semantics.array_set]
  | @cons u v us vs uv _ ih =>
    cases i with
    | zero => exact Pointwise.cons xy (by assumption)
    | succ i =>
      have nz : (↑(i+1) : Int) ≠ 0 := by omega
      have sub : (↑(i+1) : Int) - 1 = i := by omega
      rw [List.getElem?_cons_succ, Semantics.array_set, dite_eq_right nz, sub]
      specialize ih i
      generalize us[i]? = opt at ih ⊢
      generalize Semantics.array_set vs i y = res at ih ⊢
      cases opt <;> cases res <;> first | exact ih | exact Pointwise.cons uv ih

private theorem bind_ok {m : Exec α} {before after : Heap} {v : α}
    (f : α → Exec β) (h : m.run before = (.ok v, after)) :
    (m >>= f).run before = (f v).run after := by
  change ExceptT.bindCont f (m.run before).1 (m.run before).2 = _
  rw [h]
  rfl

private theorem get_ok (heap : Heap) :
    (get : Exec Heap).run heap = (.ok heap, heap) := rfl

theorem load_ok (heap : Heap) (addr : Nat) {v : Value} (h : heap[addr]? = some v) :
    (load addr).run heap = (.ok v, heap) := by
  unfold load
  rw [bind_ok _ (get_ok heap)]
  simp only [h]
  rfl

theorem update_heap (heap : Heap) (addr i : Nat) (x : Value)
    (ha : addr < heap.size) (atAddr : heap[addr]? = some (.array xs)) (hi : i < xs.length) :
    (updateArray (.ref addr) i x).run heap =
      (.ok (), heap.set addr (.array (xs.set i x))) := by
  have arr : (arrayData (.ref addr)).run heap = (.ok xs, heap) := by
    unfold arrayData
    rw [bind_ok _ (load_ok heap addr atAddr)]
    rfl
  have idx : (atIndex xs i).run heap = (.ok xs[i], heap) := by
    simp only [atIndex, List.getElem?_eq_getElem hi]
    rfl
  simp only [updateArray]
  rw [bind_ok _ arr, bind_ok _ idx]
  unfold store
  rw [bind_ok _ (get_ok heap)]
  simp only [ha, ↓reduceDIte]
  rfl

/-- Mutation has the same effect on the contents as a functional update.
All aliases of this address see the new contents. Other addresses are unchanged. -/
theorem update_correct {heap : Heap} {addr i : Nat} {x : Value} {y : Semantics.Value}
    (ha : addr < heap.size) (atAddr : heap[addr]? = some (.array xs)) (hi : i < xs.length)
    (contents : Pointwise Represents xs ys) (elem : Represents x y) :
    ∃ heap' zs,
      (updateArray (.ref addr) i x).run heap = (.ok (), heap') ∧
      Semantics.array_set ys i y = .Ok zs ∧
      (load addr).run heap' = (.ok (.array (xs.set i x)), heap') ∧
      Represents (.array (xs.set i x)) (.ArrayV zs) ∧
      (∀ j, j ≠ addr → heap'[j]? = heap[j]?) := by
  have h := contents.set_eq elem i
  rw [List.getElem?_eq_getElem hi] at h
  generalize hs : Semantics.array_set ys i y = out at h
  cases out with
  | Ok zs =>
    refine ⟨_, zs, update_heap heap addr i x ha atAddr hi, rfl, load_ok _ addr ?_, .array h, ?_⟩
    · simp
    · intro j ne
      simp [Ne.symm ne]
  | _ => exact False.elim h

end XLang.Runtime
