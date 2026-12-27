/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arrays

/-!
# Sets in the judgment

The type checker's rules for sets: a finite set of elements of a type (`Typed.finiteSet`), the
addition of an element (`Typed.setAdd`), membership (`Typed.elementOfSet`), inclusion
(`Typed.subsetOf`), union, intersection and difference (`Typed.setUnion`,
`Typed.setIntersection`, `Typed.setDifference`).

The values of `Set[T]` are the lists of distinct values of `T`, as the oracle's equality of
values compares them. That equality calls a sort's own equality, and it is stuck on closures, so
the rules ask of the element type that the oracle's equality decide Lean's equality on its
values, with some fuel, and that the values have no closures, which a set keeps without comparing
them (`EqDecided`), as on the primitive types (`eqDecided_prim`).
Then the operations compute the lists' membership, filters and unions (`set_contains_eq`,
`set_filter_eq`, `set_insert_all_eq`), which keep the elements distinct.

Sets of closures, whose elements all have closures (`CloEls`), as those of a type of functions,
are kept without comparisons: finite sets, additions and unions of them are typed without
asking anything of the equality (`Typed.finiteSetClo`, `Typed.setAddClo`, `Typed.setUnionClo`).
Their membership, inclusion and equality are the extensional propositions
(`Typed.extElementOfSet`, `Typed.extSubsetOf`, `Typed.extEquals`); intersection and difference
compare elements, so they have no such rules.
-/

namespace Stainless.Typing
open Stainless.Semantics Classical

section
variable {O : Oracle} {P : Program}

/-- The values of `t` have no closures, and the oracle's equality decides Lean's equality on
them, with some fuel. -/
def EqDecided (O : Oracle) (P : Program) (env : Env) (t : Ty) : Prop :=
  (∀ v, HasType O P env v t → contains_function v = false) ∧
  ∀ v w, HasType O P env v t → HasType O P env w t →
    ∃ n, O.value_eq P n v w = .Ok (decide (v = w))

/-- The oracle's equality is Lean's on the values of `L`, at the fuel `m`. -/
def EqAt (O : Oracle) (P : Program) (m : Int) (L : List Value) : Prop :=
  ∀ a ∈ L, ∀ b ∈ L, O.value_eq P m a b = .Ok (decide (a = b))

theorem EqAt.sub {m : Int} {L L' : List Value} (h : EqAt O P m L) (hs : ∀ x ∈ L', x ∈ L) :
    EqAt O P m L' :=
  fun a ha b hb => h a (hs a ha) b (hs b hb)

theorem fuel_list {α : Type} {Q : α → Int → Prop} (hQ : ∀ p n m, n ≤ m → Q p n → Q p m) :
    ∀ {ps : List α}, (∀ p ∈ ps, ∃ n, Q p n) → ∃ N, ∀ m, N ≤ m → ∀ p ∈ ps, Q p m
  | [], _ => ⟨0, fun _ _ p hp => by cases hp⟩
  | p :: ps, h => by
    obtain ⟨n, hn⟩ := h p List.mem_cons_self
    obtain ⟨N, hN⟩ := fuel_list hQ (ps := ps) fun q hq => h q (List.mem_cons_of_mem _ hq)
    refine ⟨max n N, fun m hm q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    · exact hQ _ _ _ (by omega) hn
    · exact hN m (by omega) q hq

/-- On finitely many values of a type whose equality the oracle decides, it decides it with
every fuel from some fuel on. -/
theorem eqAt_eventually (hO : O.Sound) {env : Env} {t : Ty} (hE : EqDecided O P env t)
    {L : List Value} (hL : ∀ v ∈ L, HasType O P env v t) :
    (∀ v ∈ L, contains_function v = false) ∧ ∃ N, ∀ m, N ≤ m → EqAt O P m L := by
  obtain ⟨N, hN⟩ := fuel_list (ps := L)
    (Q := fun a n => ∀ m, n ≤ m → ∀ b ∈ L, O.value_eq P m a b = .Ok (decide (a = b)))
    (fun _ n m hnm h k hk => h k (by omega)) fun a ha => by
      obtain ⟨N, hN⟩ := fuel_list (ps := L)
        (Q := fun b n => O.value_eq P n a b = .Ok (decide (a = b)))
        (fun b n m hnm h => (value_eq_mono_all hO.toSoundRest hnm a b).ok h)
        fun b hb => hE.2 a b (hL a ha) (hL b hb)
      exact ⟨N, fun m hm b hb => hN m hm b hb⟩
  exact ⟨fun v hv => hE.1 v (hL v hv), N, fun m hm a ha b hb => hN m hm a ha m (by omega) b hb⟩

theorem without_functions_eq_self : ∀ {xs : List Value},
    (∀ x ∈ xs, contains_function x = false) → without_functions xs = xs
  | [], _ => rfl
  | x :: rest, h => by
    rw [without_functions, dif_neg (by simp [h x List.mem_cons_self])]
    rw [without_functions_eq_self fun y hy => h y (List.mem_cons_of_mem _ hy)]

theorem set_contains_eq (hO : O.Sound) {m : Int} {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, O.value_eq P m x v = .Ok (decide (x = v))) →
    O.set_contains P m xs v = .Ok (decide (v ∈ xs))
  | [], _ => by rw [hO.set_contains]; simp
  | x :: rest, h => by
    rw [hO.set_contains]
    dsimp only
    rw [h x List.mem_cons_self]
    dsimp only
    by_cases hx : x = v
    · subst hx; simp
    · rw [set_contains_eq hO fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx, Ne.symm hx]

theorem distinct_eq (hO : O.Sound) {m : Int} : ∀ {xs : List Value},
    (∀ x ∈ xs, contains_function x = false) → EqAt O P m xs →
    distinct_values O P m xs = .Ok (decide xs.Nodup)
  | [], _, _ => by simp [distinct_values]
  | x :: rest, hc, h => by
    have hrest : ∀ y ∈ rest, contains_function y = false :=
      fun y hy => hc y (List.mem_cons_of_mem _ hy)
    rw [distinct_values, dif_neg (by simp [hc x List.mem_cons_self]),
      without_functions_eq_self hrest, set_contains_eq hO fun y hy =>
      h y (List.mem_cons_of_mem _ hy) x List.mem_cons_self]
    dsimp only
    by_cases hx : x ∈ rest
    · simp [hx]
    · rw [distinct_eq hO hrest (h.sub fun y hy => List.mem_cons_of_mem _ hy)]
      simp [hx]

theorem set_insert_eq (hO : O.Sound) {m : Int} {xs : List Value} {v : Value}
    (hc : contains_function v = false)
    (hxs : ∀ x ∈ xs, contains_function x = false)
    (h : ∀ x ∈ xs, O.value_eq P m x v = .Ok (decide (x = v))) :
    set_insert O.lowA P m xs v = .Ok (if v ∈ xs then xs else v :: xs) := by
  rw [set_insert, dif_neg (by simp [hc]), without_functions_eq_self hxs,
    Oracle.lowA_set_contains, set_contains_eq hO h]
  by_cases hv : v ∈ xs <;> simp [hv]

theorem set_insert_all_eq (hO : O.Sound) {m : Int} : ∀ {xs vs : List Value},
    EqAt O P m (xs ++ vs) → (∀ x ∈ xs, contains_function x = false) →
    (∀ v ∈ vs, contains_function v = false) →
      ∃ zs, set_insert_all O.lowA P m xs vs = .Ok zs ∧
      (xs.Nodup → zs.Nodup) ∧ ∀ z, z ∈ zs ↔ z ∈ xs ∨ z ∈ vs
  | xs, [], _, _, _ => ⟨xs, by simp [set_insert_all], id, by simp⟩
  | xs, v :: rest, h, hxs, hc => by
    rw [set_insert_all, set_insert_eq hO (hc v List.mem_cons_self) hxs
      fun x hx => h x (by simp [hx]) v (by simp)]
    dsimp only
    by_cases hv : v ∈ xs
    · simp only [hv, ↓reduceIte]
      obtain ⟨zs, hz, hnd, hm⟩ := set_insert_all_eq hO (xs := xs) (vs := rest)
        (h.sub fun y hy => by
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          rcases hy with h | h <;> simp [h]) hxs fun u hu => hc u (List.mem_cons_of_mem _ hu)
      refine ⟨zs, hz, hnd, fun z => ?_⟩
      rw [hm]; simp only [List.mem_cons]
      constructor
      · rintro (h | h)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl h
        · exact .inl hv
        · exact .inr h
    · simp only [hv, ↓reduceIte]
      obtain ⟨zs, hz, hnd, hm⟩ := set_insert_all_eq hO (xs := v :: xs) (vs := rest)
        (h.sub fun y hy => by
          simp only [List.mem_append, List.mem_cons] at hy ⊢
          rcases hy with (rfl | h) | h <;> simp [*])
        (fun u hu => by
          rcases List.mem_cons.mp hu with rfl | hu
          · exact hc u List.mem_cons_self
          · exact hxs u hu)
        fun u hu => hc u (List.mem_cons_of_mem _ hu)
      refine ⟨zs, hz, fun hxs => hnd (List.nodup_cons.mpr ⟨hv, hxs⟩), fun z => ?_⟩
      rw [hm]; simp only [List.mem_cons]
      constructor
      · rintro ((rfl | h) | h)
        · exact .inr (.inl rfl)
        · exact .inl h
        · exact .inr (.inr h)
      · rintro (h | rfl | h)
        · exact .inl (.inr h)
        · exact .inl (.inl rfl)
        · exact .inr h

theorem set_filter_eq (hO : O.Sound) {m : Int} {ys : List Value} {keep : Bool} :
    ∀ {xs : List Value}, (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P m y x = .Ok (decide (y = x))) →
      set_filter O.lowA P m xs ys keep = .Ok (xs.filter fun x => decide (x ∈ ys) == keep)
  | [], _ => by simp [set_filter]
  | x :: rest, h => by
    rw [set_filter, Oracle.lowA_set_contains, set_contains_eq hO (h x List.mem_cons_self)]
    dsimp only
    rw [set_filter_eq hO fun y hy => h y (List.mem_cons_of_mem _ hy)]
    dsimp only
    by_cases hk : decide (x ∈ ys) = keep
    · simp [hk]
    · simp [hk]

theorem subset_eq (hO : O.Sound) {m : Int} {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, O.value_eq P m y x = .Ok (decide (y = x))) →
    O.subset P m xs ys = .Ok (decide (∀ x ∈ xs, x ∈ ys))
  | [], _ => by rw [hO.subset]; simp
  | x :: rest, h => by
    rw [hO.subset]
    dsimp only
    rw [set_contains_eq hO (h x List.mem_cons_self)]
    dsimp only
    by_cases hx : x ∈ ys
    · rw [subset_eq hO fun y hy => h y (List.mem_cons_of_mem _ hy)]
      simp [hx]
    · simp [hx]

theorem hasType_set (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {t : Ty} :
    HasType O P env v (.SetType t) ↔
      ∃ b xs, v = .SetV b xs ∧ erase b = erase (O.resolve (env_types env) t) ∧
        (∀ u ∈ xs, HasType O P env u t) ∧
        ∃ n, distinct_values O P n xs = .Ok true := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try (simp at this; done)
    rename_i b xs
    simp only [Bool.and_eq_true, Oracle.fillA_true, decide_eq_true_eq] at this
    exact ⟨b, xs, rfl, this.1, (allHaveType_iff hO hV).mp this.2.1, this.2.2⟩
  · rintro ⟨b, xs, rfl, hb, hall, hd⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ ((allHaveType_iff hO hV).mpr hall)]
    simpa [hb] using hd

/-- The elements of a set are distinct, where the oracle's equality is Lean's. -/
theorem nodup_of_distinct (hO : O.Sound) {m n : Int} {xs : List Value}
    (hc : ∀ x ∈ xs, contains_function x = false) (hE : EqAt O P m xs)
    (hnm : n ≤ m) (hd : distinct_values O P n xs = .Ok true) : xs.Nodup := by
  have := (le_distinct_values hO.toSoundRest (fun a b => value_eq_mono_all hO.toSoundRest hnm a b)).ok hd
  rw [distinct_eq hO hc hE] at this
  simpa using this

theorem distinct_of_nodup (hO : O.Sound) {m : Int} {xs : List Value}
    (hc : ∀ x ∈ xs, contains_function x = false) (hE : EqAt O P m xs)
    (h : xs.Nodup) : ∃ n, distinct_values O P n xs = .Ok true :=
  ⟨m, by rw [distinct_eq hO hc hE]; simp [h]⟩

/-- The oracle's equality decides Lean's on the values of a primitive type. -/
theorem eqDecided_prim (hO : O.Sound) {A : Ty} (hA : Prim A) {env : Env} :
    EqDecided O P env A := ⟨fun v hv => by
    have := (Prim.hasType_iff hA).mp hv
    cases hA <;> cases v <;> simp [prim_has_type] at this <;> rfl, fun v w hv hw => ⟨0, by
  rw [hO.value_eq]
  have := (Prim.hasType_iff hA).mp hv
  have h' := (Prim.hasType_iff hA).mp hw
  cases hA <;> cases v <;> simp [prim_has_type] at this <;> cases w <;>
    simp [prim_has_type] at h' <;> rfl⟩⟩

theorem strict_elementOfSet : BinStrict O P .ElementOfSet (fun fuel v s => match s with
    | .SetV _ xs => (match O.set_contains P fuel xs v with
      | .Ok b => .Ok (.BoolV b) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ v s ha hb
  rw [eval]; simp only [eval_set, ha, hb]
  cases s <;> rfl

theorem strict_subsetOf : BinStrict O P .SubsetOf (fun fuel s u => match s, u with
    | .SetV _ xs, .SetV _ ys => (match O.subset P fuel xs ys with
      | .Ok b => .Ok (.BoolV b) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ s u ha hb
  rw [eval]; simp only [eval_set, ha, hb]
  cases s <;> cases u <;> rfl

theorem strict_setAdd : BinStrict O P .SetAdd (fun fuel s v => match s with
    | .SetV b xs => (match set_insert O.lowA P fuel xs v with
      | .Ok ys => .Ok (.SetV b ys) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ s v ha hb
  rw [eval]; simp only [eval_set, ha, hb]
  cases s <;> rfl

theorem strict_setUnion : BinStrict O P .SetUnion (fun fuel s u => match s, u with
    | .SetV b xs, .SetV _ ys => (match set_insert_all O.lowA P fuel xs ys with
      | .Ok zs => .Ok (.SetV b zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ s u ha hb
  rw [eval]; simp only [eval_set, ha, hb]
  cases s <;> cases u <;> rfl

theorem strict_setFilter (keep : Bool) (mk : Expr → Expr → Expr)
    (he : ∀ fuel env a b, eval O.lowA P true fuel env (mk a b) =
      (match eval_set O.lowA P true fuel env a with
      | .Ok s => (match eval_set O.lowA P true fuel env b with
        | .Ok u => (match set_filter O.lowA P fuel (set_elems s) (set_elems u) keep with
          | .Ok zs => .Ok (set_with s zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    BinStrict O P mk (fun fuel s u => match s, u with
    | .SetV b xs, .SetV _ ys => (match set_filter O.lowA P fuel xs ys keep with
      | .Ok zs => .Ok (.SetV b zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ s u ha hb
  rw [he]; simp only [eval_set, ha, hb]
  cases s <;> cases u <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- An operation of two operands, which `g` computes from the operands' values with every fuel
from some fuel on. -/
theorem Typed.binFuel (hO : O.Sound) {mk : Expr → Expr → Expr}
    {g : Int → Value → Value → Result Value} (hs : BinStrict O P mk g) {a b : Expr}
    {A B T : Ty} (ha : Typed O P S C Φ Γ a A) (hb : Typed O P S C Φ Γ b B)
    (hg : ∀ env, Sat O P Γ env → Φ env → ∀ v w, Evals O P env a v → Evals O P env b w →
      HasType O P env v A → HasType O P env w B →
      ∃ N, ∀ m, N ≤ m → ∃ r, g m v w = .Ok r ∧ HasType O P env r T) :
    Typed O P S C Φ Γ (mk a b) T :=
  .op (args := [a, b]) (As := [A, B]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ha
    · exact hb) fun env hs' hφ vs hvs hts => by
    obtain ⟨v, vs', rfl, hv, hvs'⟩ := evalsList_cons_inv hvs
    obtain ⟨w, vs'', rfl, hw, -⟩ := evalsList_cons_inv hvs'
    cases hts with
    | cons hA hts =>
      cases hts with
      | cons hB _ =>
        obtain ⟨N, hN⟩ := hg env hs' hφ v w hv hw hA hB
        obtain ⟨n, hn⟩ := hv
        obtain ⟨k, hk⟩ := hw
        obtain ⟨r, hr, hT⟩ := hN (Max.max (Max.max n k) N) (by omega)
        refine ⟨r, ⟨Max.max (Max.max n k) N, ?_⟩, hT⟩
        rw [hs _ _ _ _ _ _ (eval_mono hO (by omega) hn) (eval_mono hO (by omega) hk)]
        exact hr

/-- Two sets of a type whose equality the oracle decides, with a fuel from which it decides it
on their elements, and from which their elements are distinct. -/
theorem sets_fuel (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {t : Ty}
    (hE : EqDecided O P env t) {v w : Value}
    (hv : HasType O P env v (.SetType t)) (hw : HasType O P env w (.SetType t)) :
    ∃ b xs b' ys N, v = .SetV b xs ∧ w = .SetV b' ys ∧ erase b = erase (O.resolve (env_types env) t) ∧
      (∀ u ∈ xs ++ ys, HasType O P env u t) ∧
      ∀ m, N ≤ m → EqAt O P m (xs ++ ys) ∧ xs.Nodup ∧ ys.Nodup := by
  obtain ⟨b, xs, rfl, hb, hx, n1, hd1⟩ := (hasType_set hO hV).mp hv
  obtain ⟨b', ys, rfl, -, hy, n2, hd2⟩ := (hasType_set hO hV).mp hw
  have hall : ∀ u ∈ xs ++ ys, HasType O P env u t := fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · exact hx u h
    · exact hy u h
  obtain ⟨-, N, hN⟩ := eqAt_eventually hO hE hall
  refine ⟨b, xs, b', ys, max N (max n1 n2), rfl, rfl, hb, hall, fun m hm => ?_⟩
  have hE' := hN m (by omega)
  exact ⟨hE', nodup_of_distinct hO (fun u hu => hE.1 u (hx u hu))
      (hE'.sub fun _ h => List.mem_append_left _ h) (by omega) hd1,
    nodup_of_distinct hO (fun u hu => hE.1 u (hy u hu))
      (hE'.sub fun _ h => List.mem_append_right _ h) (by omega) hd2⟩

/-- Membership of a value in a set. -/
theorem Typed.elementOfSet (hO : O.Sound) (hV : Equivalent.RespectsValues O) {e s : Expr} {t : Ty}
    (he : Typed O P S C Φ Γ e t) (hs : Typed O P S C Φ Γ s (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.ElementOfSet e s) .BooleanType :=
  .binFuel hO strict_elementOfSet he hs fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨b, xs, rfl, -, hx, -⟩ := (hasType_set hO hV).mp hw
    obtain ⟨-, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (L := v :: xs) fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hx u hu
    refine ⟨N, fun m hm => ⟨.BoolV (decide (v ∈ xs)), ?_, hasType_bool.mpr ⟨_, rfl⟩⟩⟩
    dsimp only
    rw [set_contains_eq hO fun x hx' =>
      hN m hm x (List.mem_cons_of_mem _ hx') v List.mem_cons_self]

/-- Inclusion of sets. -/
theorem Typed.subsetOf (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.SubsetOf a b) .BooleanType :=
  .binFuel hO strict_subsetOf ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨_, xs, _, ys, N, rfl, rfl, -, -, hN⟩ := sets_fuel hO hV (hE env hs' hφ) hv hw
    refine ⟨N, fun m hm => ⟨.BoolV (decide (∀ x ∈ xs, x ∈ ys)), ?_,
      hasType_bool.mpr ⟨_, rfl⟩⟩⟩
    dsimp only
    rw [subset_eq hO fun x hx y hy => (hN m hm).1 y (by simp [hy]) x (by simp [hx])]

/-- The addition of an element to a set. -/
theorem Typed.setAdd (hO : O.Sound) (hV : Equivalent.RespectsValues O) {s e : Expr} {t : Ty}
    (hs : Typed O P S C Φ Γ s (.SetType t)) (he : Typed O P S C Φ Γ e t)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.SetAdd s e) (.SetType t) :=
  .binFuel hO strict_setAdd hs he fun env hs' hφ w v _ _ hw hv => by
    obtain ⟨b, xs, rfl, hb, hx, n1, hd⟩ := (hasType_set hO hV).mp hw
    have hall : ∀ u ∈ v :: xs, HasType O P env u t := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hx u hu
    obtain ⟨-, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) hall
    refine ⟨Max.max N n1, fun m hm => ?_⟩
    have hEm := hN m (by omega)
    have hnd := nodup_of_distinct hO (fun u hu => (hE env hs' hφ).1 u (hx u hu))
      (hEm.sub fun _ h => List.mem_cons_of_mem _ h) (by omega) hd
    dsimp only
    rw [set_insert_eq hO ((hE env hs' hφ).1 v hv)
      (fun u hu => (hE env hs' hφ).1 u (hx u hu))
      fun x hx' => hEm x (List.mem_cons_of_mem _ hx') v List.mem_cons_self]
    have hsub : ∀ z ∈ (if v ∈ xs then xs else v :: xs), z ∈ v :: xs := fun z hz => by
      split at hz
      · exact List.mem_cons_of_mem _ hz
      · exact hz
    refine ⟨_, rfl, (hasType_set hO hV).mpr ⟨b, _, rfl, hb, fun u hu => hall u (hsub u hu),
      distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u (hall u (hsub u hu)))
        (hEm.sub hsub) ?_⟩⟩
    split
    · exact hnd
    · exact List.nodup_cons.mpr ⟨by assumption, hnd⟩

/-- The union of sets. -/
theorem Typed.setUnion (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.SetUnion a b) (.SetType t) :=
  .binFuel hO strict_setUnion ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨b, xs, _, ys, N, rfl, rfl, hb, hall, hN⟩ := sets_fuel hO hV (hE env hs' hφ) hv hw
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨hEm, hnd, -⟩ := hN m hm
    obtain ⟨zs, hz, hznd, hzm⟩ := set_insert_all_eq hO hEm
      (fun u hu => (hE env hs' hφ).1 u (hall u (List.mem_append_left _ hu)))
      fun u hu => (hE env hs' hφ).1 u (hall u (List.mem_append_right _ hu))
    dsimp only
    rw [hz]
    have hsub : ∀ z ∈ zs, z ∈ xs ++ ys := fun z h => List.mem_append.mpr ((hzm z).mp h)
    exact ⟨_, rfl, (hasType_set hO hV).mpr ⟨b, zs, rfl, hb, fun u hu => hall u (hsub u hu),
      distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u (hall u (hsub u hu)))
        (hEm.sub hsub) (hznd hnd)⟩⟩

theorem Typed.setFilter (hO : O.Sound) (hV : Equivalent.RespectsValues O) {keep : Bool}
    {mk : Expr → Expr → Expr}
    (hs : BinStrict O P mk (fun fuel s u => match s, u with
      | .SetV b xs, .SetV _ ys => (match set_filter O.lowA P fuel xs ys keep with
        | .Ok zs => .Ok (.SetV b zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | _, _ => .Stuck))
    {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (mk a b) (.SetType t) :=
  .binFuel hO hs ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨b, xs, _, ys, N, rfl, rfl, hb, hall, hN⟩ := sets_fuel hO hV (hE env hs' hφ) hv hw
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨hEm, hnd, -⟩ := hN m hm
    dsimp only
    rw [set_filter_eq hO fun x hx y hy => hEm y (by simp [hy]) x (by simp [hx])]
    have hsub : ∀ z ∈ xs.filter (fun x => decide (x ∈ ys) == keep), z ∈ xs ++ ys :=
      fun z h => List.mem_append_left _ (List.mem_filter.mp h).1
    exact ⟨_, rfl, (hasType_set hO hV).mpr ⟨b, _, rfl, hb, fun u hu => hall u (hsub u hu),
      distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u (hall u (hsub u hu)))
        (hEm.sub hsub) (hnd.filter _)⟩⟩

/-- A finite set of elements of a type. -/
theorem Typed.finiteSet (hO : O.Sound) (hV : Equivalent.RespectsValues O) {es : List Expr} {t : Ty}
    (he : ∀ e ∈ es, Typed O P S C Φ Γ e t)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.FiniteSet es t) (.SetType t) :=
  .op (args := es) (As := List.replicate es.length t) (by simp)
    (fun e A h => by
      obtain ⟨rfl⟩ := List.eq_of_mem_replicate (List.of_mem_zip h).2
      exact he e (List.of_mem_zip h).1)
    fun env hs' hφ vs hvs hts => by
    have hall := argsHaveTypes_replicate hts
    obtain ⟨-, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) hall
    obtain ⟨n, hn⟩ := hvs
    have hEm := hN (Max.max n N) (by omega)
    obtain ⟨zs, hz, hznd, hzm⟩ := set_insert_all_eq hO (xs := []) (vs := vs) (by simpa using hEm)
      (fun _ h => by cases h)
      fun u hu => (hE env hs' hφ).1 u (hall u hu)
    have hsub : ∀ z ∈ zs, z ∈ vs := fun z h => by simpa using (hzm z).mp h
    refine ⟨.SetV (O.resolve (env_types env) t) zs, ⟨Max.max n N, ?_⟩,
      (hasType_set hO hV).mpr ⟨_, zs, rfl, rfl, fun u hu => hall u (hsub u hu),
        distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u (hall u (hsub u hu)))
          (hEm.sub hsub) (hznd List.nodup_nil)⟩⟩
    rw [eval, eval_list_mono hO (by omega) hn]
    dsimp only
    rw [hz]
    rfl

/-- The intersection of sets. -/
theorem Typed.setIntersection (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr}
    {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.SetIntersection a b) (.SetType t) :=
  .setFilter hO hV (strict_setFilter true _ fun _ _ _ _ => by rw [eval]; rfl) ha hb hE

/-- The difference of sets. -/
theorem Typed.setDifference (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.SetDifference a b) (.SetType t) :=
  .setFilter hO hV (strict_setFilter false _ fun _ _ _ _ => by rw [eval]; rfl) ha hb hE

/-! ## Sets of closures

A set keeps the elements with closures without comparing them, so a set of elements that all
have closures, as those of a type of functions, is any list of them (`CloEls`): a finite set,
the addition of an element and the union are typed without asking the oracle's equality to
decide anything. Membership, inclusion and equality are then the extensional propositions,
which the semantics evaluates to propositions. -/

/-- The values of `t` all have closures. -/
def CloEls (O : Oracle) (P : Program) (env : Env) (t : Ty) : Prop :=
  ∀ v, HasType O P env v t → contains_function v = true

theorem distinct_clo {Q : Oracle} {m : Int} : ∀ {xs : List Value},
    (∀ x ∈ xs, contains_function x = true) → distinct_values Q P m xs = .Ok true
  | [], _ => by simp [distinct_values]
  | x :: rest, h => by
    rw [distinct_values, dif_pos (h x List.mem_cons_self)]
    exact distinct_clo fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem set_insert_clo {Q : Oracle} {m : Int} {xs : List Value} {v : Value}
    (h : contains_function v = true) : set_insert Q P m xs v = .Ok (v :: xs) := by
  rw [set_insert, dif_pos h]

theorem set_insert_all_clo {Q : Oracle} {m : Int} : ∀ {xs vs : List Value},
    (∀ v ∈ vs, contains_function v = true) → set_insert_all Q P m xs vs = .Ok (vs.reverse ++ xs)
  | xs, [], _ => by simp [set_insert_all]
  | xs, v :: rest, h => by
    rw [set_insert_all, set_insert_clo (h v List.mem_cons_self)]
    dsimp only
    rw [set_insert_all_clo fun u hu => h u (List.mem_cons_of_mem _ hu)]
    simp

/-- The addition of an element to a set of closures. -/
theorem Typed.setAddClo (hO : O.Sound) (hV : Equivalent.RespectsValues O) {s e : Expr} {t : Ty}
    (hs : Typed O P S C Φ Γ s (.SetType t)) (he : Typed O P S C Φ Γ e t)
    (hC : ∀ env, Sat O P Γ env → Φ env → CloEls O P env t) :
    Typed O P S C Φ Γ (.SetAdd s e) (.SetType t) :=
  .binFuel hO strict_setAdd hs he fun env hs' hφ w v _ _ hw hv => by
    obtain ⟨b, xs, rfl, hb, hx, -⟩ := (hasType_set hO hV).mp hw
    have hall : ∀ u ∈ v :: xs, HasType O P env u t := fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · exact hx u hu
    refine ⟨0, fun m _ => ?_⟩
    dsimp only
    rw [set_insert_clo (hC env hs' hφ v hv)]
    exact ⟨_, rfl, (hasType_set hO hV).mpr ⟨b, _, rfl, hb, hall,
      0, distinct_clo fun u hu => hC env hs' hφ u (hall u hu)⟩⟩

/-- The union of sets of closures. -/
theorem Typed.setUnionClo (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.SetType t)) (hb : Typed O P S C Φ Γ b (.SetType t))
    (hC : ∀ env, Sat O P Γ env → Φ env → CloEls O P env t) :
    Typed O P S C Φ Γ (.SetUnion a b) (.SetType t) :=
  .binFuel hO strict_setUnion ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨b, xs, rfl, hb, hx, -⟩ := (hasType_set hO hV).mp hv
    obtain ⟨b', ys, rfl, -, hy, -⟩ := (hasType_set hO hV).mp hw
    have hall : ∀ u ∈ ys.reverse ++ xs, HasType O P env u t := fun u hu => by
      rcases List.mem_append.mp hu with h | h
      · exact hy u (List.mem_reverse.mp h)
      · exact hx u h
    refine ⟨0, fun m _ => ?_⟩
    dsimp only
    rw [set_insert_all_clo fun u hu => hC env hs' hφ u (hy u hu)]
    exact ⟨_, rfl, (hasType_set hO hV).mpr ⟨b, _, rfl, hb, hall,
      0, distinct_clo fun u hu => hC env hs' hφ u (hall u hu)⟩⟩

/-- A finite set of closures. -/
theorem Typed.finiteSetClo (hO : O.Sound) (hV : Equivalent.RespectsValues O) {es : List Expr}
    {t : Ty}
    (he : ∀ e ∈ es, Typed O P S C Φ Γ e t)
    (hC : ∀ env, Sat O P Γ env → Φ env → CloEls O P env t) :
    Typed O P S C Φ Γ (.FiniteSet es t) (.SetType t) :=
  .op (args := es) (As := List.replicate es.length t) (by simp)
    (fun e A h => by
      obtain ⟨rfl⟩ := List.eq_of_mem_replicate (List.of_mem_zip h).2
      exact he e (List.of_mem_zip h).1)
    fun env hs' hφ vs hvs hts => by
    have hall := argsHaveTypes_replicate hts
    obtain ⟨n, hn⟩ := hvs
    have hall' : ∀ u ∈ vs.reverse ++ [], HasType O P env u t := fun u hu => by
      simp only [List.append_nil, List.mem_reverse] at hu
      exact hall u hu
    refine ⟨.SetV (O.resolve (env_types env) t) (vs.reverse ++ []), ⟨n, ?_⟩,
      (hasType_set hO hV).mpr ⟨_, _, rfl, rfl, hall',
        0, distinct_clo fun u hu => hC env hs' hφ u (hall' u hu)⟩⟩
    rw [eval, hn]
    dsimp only
    rw [set_insert_all_clo fun u hu => hC env hs' hφ u (hall u hu)]
    rfl

/-- The extensional equality of two values, as of two sets of closures: a proposition. -/
theorem Typed.extEquals {a b : Expr} : Typed O P S C Φ Γ (.ExtEquals a b) .PropType :=
  .op (args := []) (As := []) rfl (by simp) fun env _ _ _ _ _ =>
    ⟨_, ⟨0, by rw [eval]⟩, Oracle.DetA.leaf fun _ _ => rfl⟩

/-- The extensional membership of a value in a set: a proposition. -/
theorem Typed.extElementOfSet {e s : Expr} :
    Typed O P S C Φ Γ (.ExtElementOfSet e s) .PropType :=
  .op (args := []) (As := []) rfl (by simp) fun env _ _ _ _ _ =>
    ⟨_, ⟨0, by rw [eval]⟩, Oracle.DetA.leaf fun _ _ => rfl⟩

/-- The extensional inclusion of sets: a proposition. -/
theorem Typed.extSubsetOf {a b : Expr} : Typed O P S C Φ Γ (.ExtSubsetOf a b) .PropType :=
  .op (args := []) (As := []) rfl (by simp) fun env _ _ _ _ _ =>
    ⟨_, ⟨0, by rw [eval]⟩, Oracle.DetA.leaf fun _ _ => rfl⟩

end

end Stainless.Typing
