/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Maps

/-!
# Bags in the judgment

The type checker's rules for bags: the addition of an element (`Typed.bagAdd`), the
multiplicity of an element (`Typed.multiplicityInBag`), and union, intersection and difference
(`Typed.bagUnion`, `Typed.bagIntersection`, `Typed.bagDifference`), and the finite bags and
maps (`Typed.finiteBag`, `Typed.finiteMap`). The values of `Bag[T]` are
lists of entries of distinct elements of `T` with positive counts. As for sets, the rules ask of
the element type that the oracle's equality decide Lean's equality on its values (`EqDecided`).
-/

namespace Stainless.Typing
open Stainless.Semantics Classical

section
variable {O : Oracle} {P : Program}

theorem bagHasType_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {t : Ty} :
    ∀ {xs : List BagEntry},
    O.DetA (.bag_has_type P env xs t) true ↔
      ∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ HasType O P env x t
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ => Oracle.DetA.leaf fun _ _ => rfl⟩
  | .BagEntry x n :: xs => by
    constructor
    · intro h
      have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
        (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
      simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true, decide_eq_true_eq] at this
      intro a k hak
      rcases List.mem_cons.mp hak with heq | hak
      · cases heq; exact this.1
      · exact (bagHasType_iff hO hV).mp this.2 a k hak
    · intro h
      refine Oracle.DetA.step hO hV fun qa hqa => ?_
      have h0 := h x n List.mem_cons_self
      simp only [Oracle.rhsWith]
      rw [hqa _ _ h0.2,
        hqa _ _ ((bagHasType_iff hO hV).mpr fun a k hak => h a k (List.mem_cons_of_mem _ hak))]
      simp [h0.1]

theorem mem_bag_elems {x : Value} : ∀ {xs : List BagEntry},
    x ∈ bag_elems xs ↔ ∃ n, BagEntry.BagEntry x n ∈ xs
  | [] => by simp [bag_elems]
  | .BagEntry y k :: xs => by
    simp only [bag_elems, List.mem_cons, mem_bag_elems]
    constructor
    · rintro (rfl | ⟨n, hn⟩)
      · exact ⟨k, .inl rfl⟩
      · exact ⟨n, .inr hn⟩
    · rintro ⟨n, h | h⟩
      · cases h; exact .inl rfl
      · exact .inr ⟨n, h⟩

theorem hasType_bag (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {t : Ty} :
    HasType O P env v (.BagType t) ↔
      ∃ b xs, v = .BagV b xs ∧ erase b = erase (O.resolve (env_types env) t) ∧
        (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ HasType O P env x t) ∧
        ∃ n, distinct_values O P n (bag_elems xs) = .Ok true := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try (simp at this; done)
    rename_i b xs
    simp only [Bool.and_eq_true, Oracle.fillA_true, decide_eq_true_eq] at this
    exact ⟨b, xs, rfl, this.1, (bagHasType_iff hO hV).mp this.2.1, this.2.2⟩
  · rintro ⟨b, xs, rfl, hb, hxs, hn⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ ((bagHasType_iff hO hV).mpr hxs)]
    simpa [hb] using hn

/-- The entries of a bag: elements of `t` of positive counts, and distinct elements. -/
def BagGood (O : Oracle) (P : Program) (env : Env) (t : Ty) (xs : List BagEntry) : Prop :=
  (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ HasType O P env x t) ∧ (bag_elems xs).Nodup

theorem bag_get_ok (hO : O.Sound) {m : Int} {v : Value} : ∀ {xs : List BagEntry},
    (∀ x ∈ bag_elems xs, O.value_eq P m x v = .Ok (decide (x = v))) →
    ∃ n, O.bag_get P m xs v = .Ok n
  | [], _ => ⟨0, by rw [hO.bag_get]⟩
  | .BagEntry x k :: rest, h => by
    rw [hO.bag_get]
    dsimp only
    rw [h x (by simp [bag_elems])]
    by_cases hx : x = v
    · subst hx; exact ⟨k, by simp⟩
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceDIte]
      exact bag_get_ok hO fun y hy => h y (by simp [bag_elems, hy])

theorem bag_remove_eq (hO : O.Sound) {m : Int} {v : Value} : ∀ {xs : List BagEntry},
    (∀ x ∈ bag_elems xs, O.value_eq P m x v = .Ok (decide (x = v))) →
    ∃ ys, bag_remove O.lowA P m xs v = .Ok ys ∧ (∀ e ∈ ys, e ∈ xs) ∧
      ((bag_elems xs).Nodup → (bag_elems ys).Nodup ∧ v ∉ bag_elems ys)
  | [], _ => ⟨[], by simp [bag_remove], by simp, fun _ => by simp [bag_elems]⟩
  | .BagEntry x k :: rest, h => by
    rw [bag_remove, Oracle.lowA_value_eq]
    rw [h x (by simp [bag_elems])]
    by_cases hx : x = v
    · subst hx
      simp only [decide_true, ↓reduceDIte]
      obtain ⟨ys, hys, hsub, hnd⟩ := bag_remove_eq hO (xs := rest) fun y hy =>
        h y (by simp [bag_elems, hy])
      refine ⟨ys, hys, fun e he => List.mem_cons_of_mem _ (hsub e he), fun hn => ?_⟩
      simp only [bag_elems, List.nodup_cons] at hn
      exact hnd hn.2
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceDIte]
      obtain ⟨ys, hys, hsub, hnd⟩ := bag_remove_eq hO (xs := rest) fun y hy =>
        h y (by simp [bag_elems, hy])
      rw [hys]
      refine ⟨.BagEntry x k :: ys, rfl, fun e he => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub e he)
      · simp only [bag_elems, List.nodup_cons] at hn
        obtain ⟨h1, h2⟩ := hnd hn.2
        refine ⟨?_, ?_⟩
        · simp only [bag_elems, List.nodup_cons]
          refine ⟨fun hx' => hn.1 ?_, h1⟩
          obtain ⟨n, hn'⟩ := mem_bag_elems.mp hx'
          exact mem_bag_elems.mpr ⟨n, hsub _ hn'⟩
        · simp only [bag_elems, List.mem_cons, not_or]
          exact ⟨Ne.symm hx, h2⟩

theorem bag_set_good (hO : O.Sound) {m : Int} {env : Env} {t : Ty} {xs : List BagEntry}
    {v : Value} {n : Int} (hv : ∀ x ∈ bag_elems xs, O.value_eq P m x v = .Ok (decide (x = v)))
    (hg : BagGood O P env t xs) (hvt : HasType O P env v t) :
    ∃ ys, bag_set O.lowA P m xs v n = .Ok ys ∧ BagGood O P env t ys ∧
      ∀ x ∈ bag_elems ys, x = v ∨ x ∈ bag_elems xs := by
  obtain ⟨zs, hzs, hsub, hnd⟩ := bag_remove_eq hO hv
  obtain ⟨h1, h2⟩ := hnd hg.2
  have hz : ∀ x ∈ bag_elems zs, x ∈ bag_elems xs := fun x hx => by
    obtain ⟨k, hk⟩ := mem_bag_elems.mp hx
    exact mem_bag_elems.mpr ⟨k, hsub _ hk⟩
  rw [bag_set, hzs]
  dsimp only
  by_cases hn : 0 < n
  · simp only [hn, ↓reduceDIte]
    refine ⟨_, rfl, ⟨fun a k hak => ?_, ?_⟩, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hak with heq | hak
      · cases heq; exact ⟨hn, hvt⟩
      · exact hg.1 a k (hsub _ hak)
    · simp only [bag_elems, List.nodup_cons]; exact ⟨h2, h1⟩
    · simp only [bag_elems, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact .inl rfl
      · exact .inr (hz x hx)
  · simp only [hn, ↓reduceDIte]
    exact ⟨_, rfl, ⟨fun a k hak => hg.1 a k (hsub _ hak), h1⟩, fun x hx => .inr (hz x hx)⟩

theorem bag_merge_good (hO : O.Sound) {m : Int} {env : Env} {t : Ty} {op : BagOp}
    {ys : List BagEntry} (L : List Value) (hE : EqAt O P m L)
    (hys : ∀ x ∈ bag_elems ys, x ∈ L) :
    ∀ {xs acc : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → x ∈ L ∧ HasType O P env x t) →
      (∀ x ∈ bag_elems acc, x ∈ L) → BagGood O P env t acc →
      ∃ zs, bag_merge O.lowA P m op acc xs ys = .Ok zs ∧ BagGood O P env t zs ∧
        ∀ x ∈ bag_elems zs, x ∈ L
  | [], acc, _, hacc, hg => ⟨acc, by rw [bag_merge], hg, hacc⟩
  | .BagEntry x n :: rest, acc, hxs, hacc, hg => by
    rw [bag_merge]
    obtain ⟨hxL, hxt⟩ := hxs x n List.mem_cons_self
    obtain ⟨k, hk⟩ := bag_get_ok hO (xs := ys) (v := x) fun y hy => hE y (hys y hy) x hxL
    rw [Oracle.lowA_bag_get, hk]
    dsimp only
    obtain ⟨zs, hzs, hzg, hzk⟩ := bag_set_good hO (n := bag_combine op n k)
      (fun y hy => hE y (hacc y hy) x hxL) hg hxt
    rw [hzs]
    dsimp only
    refine bag_merge_good hO L hE hys (fun y j h => hxs y j (List.mem_cons_of_mem _ h))
      (fun y hy => ?_) hzg
    rcases hzk y hy with rfl | h
    · exact hxL
    · exact hacc y h

theorem bag_add_all_good (hO : O.Sound) {m : Int} {env : Env} {t : Ty}
    (L : List Value) (hE : EqAt O P m L) :
    ∀ {xs acc : List BagEntry}, (∀ x n, BagEntry.BagEntry x n ∈ xs → x ∈ L ∧ HasType O P env x t) →
      (∀ x ∈ bag_elems acc, x ∈ L) → BagGood O P env t acc →
      ∃ zs, bag_add_all O.lowA P m acc xs = .Ok zs ∧ BagGood O P env t zs ∧
        ∀ x ∈ bag_elems zs, x ∈ L
  | [], acc, _, hacc, hg => ⟨acc, by rw [bag_add_all], hg, hacc⟩
  | .BagEntry x n :: rest, acc, hxs, hacc, hg => by
    rw [bag_add_all]
    obtain ⟨hxL, hxt⟩ := hxs x n List.mem_cons_self
    obtain ⟨k, hk⟩ := bag_get_ok hO (xs := acc) (v := x) fun y hy => hE y (hacc y hy) x hxL
    rw [Oracle.lowA_bag_get, hk]
    dsimp only
    obtain ⟨zs, hzs, hzg, hzk⟩ := bag_set_good hO (n := k + n)
      (fun y hy => hE y (hacc y hy) x hxL) hg hxt
    rw [hzs]
    dsimp only
    refine bag_add_all_good hO L hE (fun y j h => hxs y j (List.mem_cons_of_mem _ h))
      (fun y hy => ?_) hzg
    rcases hzk y hy with rfl | h
    · exact hxL
    · exact hacc y h

theorem strict_bagAdd : BinStrict O P .BagAdd (fun fuel b v => match b with
    | .BagV base xs => (match O.bag_get P fuel xs v with
      | .Ok n => (match bag_set O.lowA P fuel xs v (n + 1) with
        | .Ok ys => .Ok (.BagV base ys) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ b v ha hb
  rw [eval]; simp only [eval_bag, ha, hb]
  cases b <;> rfl

theorem strict_multiplicity : BinStrict O P .MultiplicityInBag (fun fuel v b => match b with
    | .BagV _ xs => (match O.bag_get P fuel xs v with
      | .Ok n => .Ok (.IntV n) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ v b ha hb
  rw [eval]; simp only [eval_bag, ha, hb]
  cases b <;> rfl

theorem strict_bagUnion : BinStrict O P .BagUnion (fun fuel b c => match b, c with
    | .BagV base xs, .BagV _ ys => (match bag_add_all O.lowA P fuel xs ys with
      | .Ok zs => .Ok (.BagV base zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ b c ha hb
  rw [eval]; simp only [eval_bag, ha, hb]
  cases b <;> cases c <;> rfl

theorem strict_bagMerge (op : BagOp) (mk : Expr → Expr → Expr)
    (he : ∀ fuel env a b, eval O.lowA P true fuel env (mk a b) =
      (match eval_bag O.lowA P true fuel env a with
      | .Ok bv => (match eval_bag O.lowA P true fuel env b with
        | .Ok cv => (match bag_merge O.lowA P fuel op [] (bag_entries bv) (bag_entries cv) with
          | .Ok zs => .Ok (bag_with bv zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    BinStrict O P mk (fun fuel b c => match b, c with
    | .BagV base xs, .BagV _ ys => (match bag_merge O.lowA P fuel op [] xs ys with
      | .Ok zs => .Ok (.BagV base zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ b c ha hb
  rw [he]; simp only [eval_bag, ha, hb]
  cases b <;> cases c <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- Two bags of a type whose equality the oracle decides, with a fuel from which it decides it
on their elements, and from which their elements are distinct. -/
theorem bags_fuel (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {t : Ty}
    (hE : EqDecided O P env t) {v w : Value}
    (hv : HasType O P env v (.BagType t)) (hw : HasType O P env w (.BagType t)) :
    ∃ b xs b' ys N, v = .BagV b xs ∧ w = .BagV b' ys ∧ erase b = erase (O.resolve (env_types env) t) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ xs → 0 < n ∧ HasType O P env x t) ∧
      (∀ x n, BagEntry.BagEntry x n ∈ ys → 0 < n ∧ HasType O P env x t) ∧
      ∀ m, N ≤ m → EqAt O P m (bag_elems xs ++ bag_elems ys) ∧ (bag_elems xs).Nodup := by
  obtain ⟨b, xs, rfl, hb, hx, n1, hd1⟩ := (hasType_bag hO hV).mp hv
  obtain ⟨b', ys, rfl, -, hy, -⟩ := (hasType_bag hO hV).mp hw
  obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO hE (L := bag_elems xs ++ bag_elems ys) fun u hu => by
    rcases List.mem_append.mp hu with h | h
    · obtain ⟨n, hn⟩ := mem_bag_elems.mp h; exact (hx _ _ hn).2
    · obtain ⟨n, hn⟩ := mem_bag_elems.mp h; exact (hy _ _ hn).2
  refine ⟨b, xs, b', ys, Max.max N n1, rfl, rfl, hb, hx, hy, fun m hm => ?_⟩
  have hE' := hN m (by omega)
  exact ⟨hE', nodup_of_distinct hO (fun u hu => hcL u (List.mem_append_left _ hu))
    (hE'.sub fun _ h => List.mem_append_left _ h) (by omega) hd1⟩

/-- The addition of an element to a bag. -/
theorem Typed.bagAdd (hO : O.Sound) (hV : Equivalent.RespectsValues O) {b e : Expr} {t : Ty}
    (hb : Typed O P S C Φ Γ b (.BagType t)) (he : Typed O P S C Φ Γ e t)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.BagAdd b e) (.BagType t) :=
  .binFuel hO strict_bagAdd hb he fun env hs' hφ w v _ _ hw hv => by
    obtain ⟨base, xs, rfl, hbase, hx, n1, hd⟩ := (hasType_bag hO hV).mp hw
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (L := v :: bag_elems xs) fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · obtain ⟨n, hn⟩ := mem_bag_elems.mp hu; exact (hx _ _ hn).2
    refine ⟨Max.max N n1, fun m hm => ?_⟩
    have hEm := hN m (by omega)
    have hnd := nodup_of_distinct hO (fun u hu => hcL u (List.mem_cons_of_mem _ hu))
      (hEm.sub fun _ h => List.mem_cons_of_mem _ h) (by omega) hd
    have hv' : ∀ x ∈ bag_elems xs, O.value_eq P m x v = .Ok (decide (x = v)) :=
      fun x hx' => hEm x (List.mem_cons_of_mem _ hx') v List.mem_cons_self
    obtain ⟨k, hk⟩ := bag_get_ok hO hv'
    obtain ⟨ys, hys, hyg, hyk⟩ := bag_set_good hO (n := k + 1) hv' ⟨hx, hnd⟩ hv
    dsimp only
    rw [hk]
    dsimp only
    rw [hys]
    have hsubY : ∀ x ∈ bag_elems ys, x ∈ v :: bag_elems xs := fun x hx => by
      rcases hyk x hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    refine ⟨_, rfl, (hasType_bag hO hV).mpr ⟨base, ys, rfl, hbase, hyg.1,
      distinct_of_nodup hO (fun u hu => hcL u (hsubY u hu)) (hEm.sub hsubY) hyg.2⟩⟩

/-- The multiplicity of an element in a bag. -/
theorem Typed.multiplicityInBag (hO : O.Sound) (hV : Equivalent.RespectsValues O) {e b : Expr}
    {t : Ty}
    (he : Typed O P S C Φ Γ e t) (hb : Typed O P S C Φ Γ b (.BagType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.MultiplicityInBag e b) .IntegerType :=
  .binFuel hO strict_multiplicity he hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨base, xs, rfl, -, hx, -⟩ := (hasType_bag hO hV).mp hw
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (L := v :: bag_elems xs) fun u hu => by
      rcases List.mem_cons.mp hu with rfl | hu
      · exact hv
      · obtain ⟨n, hn⟩ := mem_bag_elems.mp hu; exact (hx _ _ hn).2
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨k, hk⟩ := bag_get_ok hO (xs := xs) (v := v) fun x hx' =>
      hN m hm x (List.mem_cons_of_mem _ hx') v List.mem_cons_self
    dsimp only
    rw [hk]
    exact ⟨_, rfl, hasType_int.mpr ⟨_, rfl⟩⟩

/-- The union of bags, which adds the counts. -/
theorem Typed.bagUnion (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.BagType t)) (hb : Typed O P S C Φ Γ b (.BagType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.BagUnion a b) (.BagType t) :=
  .binFuel hO strict_bagUnion ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨base, xs, _, ys, N, rfl, rfl, hb, hx, hy, hN⟩ := bags_fuel hO hV (hE env hs' hφ) hv hw
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨hEm, hnd⟩ := hN m hm
    obtain ⟨zs, hzs, hzg, hzk⟩ := bag_add_all_good hO (env := env) (t := t) _ hEm (xs := ys)
      (acc := xs) (fun x n h => ⟨by simp [mem_bag_elems.mpr ⟨n, h⟩], (hy x n h).2⟩)
      (fun x h => by simp [h]) ⟨hx, hnd⟩
    dsimp only
    rw [hzs]
    exact ⟨_, rfl, (hasType_bag hO hV).mpr ⟨base, zs, rfl, hb, hzg.1,
      distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u
        (let ⟨_, hn⟩ := mem_bag_elems.mp hu; (hzg.1 _ _ hn).2)) (hEm.sub hzk) hzg.2⟩⟩

theorem Typed.bagMerge (hO : O.Sound) (hV : Equivalent.RespectsValues O) {op : BagOp}
    {mk : Expr → Expr → Expr}
    (hs : BinStrict O P mk (fun fuel b c => match b, c with
      | .BagV base xs, .BagV _ ys => (match bag_merge O.lowA P fuel op [] xs ys with
        | .Ok zs => .Ok (.BagV base zs) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | _, _ => .Stuck))
    {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.BagType t)) (hb : Typed O P S C Φ Γ b (.BagType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (mk a b) (.BagType t) :=
  .binFuel hO hs ha hb fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨base, xs, _, ys, N, rfl, rfl, hb, hx, -, hN⟩ := bags_fuel hO hV (hE env hs' hφ) hv hw
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨hEm, -⟩ := hN m hm
    obtain ⟨zs, hzs, hzg, hzk⟩ := bag_merge_good hO (env := env) (t := t) (op := op) _ hEm
      (ys := ys) (fun x h => by simp [h]) (xs := xs) (acc := [])
      (fun x n h => ⟨by simp [mem_bag_elems.mpr ⟨n, h⟩], (hx x n h).2⟩)
      (fun x h => by simp [bag_elems] at h) ⟨fun _ _ h => (by cases h), by simp [bag_elems]⟩
    dsimp only
    rw [hzs]
    exact ⟨_, rfl, (hasType_bag hO hV).mpr ⟨base, zs, rfl, hb, hzg.1,
      distinct_of_nodup hO (fun u hu => (hE env hs' hφ).1 u
        (let ⟨_, hn⟩ := mem_bag_elems.mp hu; (hzg.1 _ _ hn).2)) (hEm.sub hzk) hzg.2⟩⟩

/-- The intersection of bags, which takes the least counts. -/
theorem Typed.bagIntersection (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr}
    {t : Ty}
    (ha : Typed O P S C Φ Γ a (.BagType t)) (hb : Typed O P S C Φ Γ b (.BagType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.BagIntersection a b) (.BagType t) :=
  .bagMerge hO hV (strict_bagMerge .IntersectionOp _ fun _ _ _ _ => by rw [eval]; rfl) ha hb hE

/-- The difference of bags, which subtracts the counts. -/
theorem Typed.bagDifference (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a b : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.BagType t)) (hb : Typed O P S C Φ Γ b (.BagType t))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.BagDifference a b) (.BagType t) :=
  .bagMerge hO hV (strict_bagMerge .DifferenceOp _ fun _ _ _ _ => by rw [eval]; rfl) ha hb hE


/-! ## Finite maps and bags -/

/-- The keys and values of pairs, in order. -/
def pairArgs : List ExprPair → List Expr
  | [] => []
  | .ExprPair k v :: ps => k :: v :: pairArgs ps

/-- The types of the keys and values of pairs, in order. -/
def pairTys (t u : Ty) : List ExprPair → List Ty
  | [] => []
  | _ :: ps => t :: u :: pairTys t u ps

/-- The values at even positions: the keys of a list of keys and values. -/
def pairKeys : List Value → List Value
  | a :: _ :: r => a :: pairKeys r
  | _ => []

theorem pairArgs_length {t u : Ty} : ∀ ps, (pairArgs ps).length = (pairTys t u ps).length
  | [] => rfl
  | .ExprPair _ _ :: ps => by simp [pairArgs, pairTys, pairArgs_length (t := t) (u := u) ps]

theorem mem_zip_pairs {t u : Ty} : ∀ {ps : List ExprPair} {a : Expr} {A : Ty},
    (a, A) ∈ (pairArgs ps).zip (pairTys t u ps) →
      ∃ k v, ExprPair.ExprPair k v ∈ ps ∧ ((a = k ∧ A = t) ∨ (a = v ∧ A = u))
  | [], _, _, h => by simp [pairArgs] at h
  | .ExprPair k v :: ps, a, A, h => by
    simp only [pairArgs, pairTys, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
    · exact ⟨_, _, List.mem_cons_self, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨_, _, List.mem_cons_self, .inr ⟨rfl, rfl⟩⟩
    · obtain ⟨k', v', hm, h'⟩ := mem_zip_pairs h
      exact ⟨k', v', List.mem_cons_of_mem _ hm, h'⟩

theorem pairKeys_types {env : Env} {t u : Ty} : ∀ {ps : List ExprPair} {vs : List Value},
    ArgsHaveTypes O P env vs (pairTys t u ps) → ∀ x ∈ pairKeys vs, HasType O P env x t
  | [], _, h => by cases h; simp [pairKeys]
  | _ :: ps, _, h => by
    cases h with
    | cons ha h =>
      cases h with
      | cons hb h =>
        intro x hx
        simp only [pairKeys, List.mem_cons] at hx
        rcases hx with rfl | hx
        · exact ha
        · exact pairKeys_types h x hx

theorem eval_map_entries_good (hO : O.Sound) {m : Int} {env : Env} {t u : Ty}
    {L : List Value} (hE : EqAt O P m L) :
    ∀ {ps : List ExprPair} {vs : List Value} {acc : List MapEntry},
      eval_list O.lowA P true m env (pairArgs ps) = .Ok vs → ArgsHaveTypes O P env vs (pairTys t u ps) →
      (∀ x ∈ pairKeys vs, x ∈ L) → (∀ x ∈ map_keys acc, x ∈ L) → MapGood O P env t u acc →
      ∃ zs, eval_map_entries O.lowA P true m env acc ps = .Ok zs ∧ MapGood O P env t u zs ∧
        ∀ x ∈ map_keys zs, x ∈ L
  | [], _, acc, _, _, _, hacc, hg => ⟨acc, by rw [eval_map_entries], hg, hacc⟩
  | .ExprPair k v :: ps, _, acc, hev, hts, hkL, hacc, hg => by
    obtain ⟨a, vs1, rfl, hka, hev1⟩ := eval_list_cons_ok hev
    obtain ⟨b, vs2, rfl, hvb, hev2⟩ := eval_list_cons_ok hev1
    cases hts with
    | cons hat hts =>
      cases hts with
      | cons hbu hts =>
        have haL : a ∈ L := hkL a (by simp [pairKeys])
        rw [eval_map_entries, hka]
        dsimp only
        rw [hvb]
        dsimp only
        obtain ⟨ys, hys, hyg, hyk⟩ :=
          map_put_good hO (fun x hx => hE x (hacc x hx) a haL) hg hat hbu
        rw [hys]
        dsimp only
        refine eval_map_entries_good hO hE hev2 hts (fun x hx => hkL x (by simp [pairKeys, hx]))
          (fun x hx => ?_) hyg
        rcases hyk x hx with rfl | h
        · exact haL
        · exact hacc x h

theorem eval_bag_entries_good (hO : O.Sound) {m : Int} {env : Env} {t : Ty}
    {L : List Value} (hE : EqAt O P m L) :
    ∀ {ps : List ExprPair} {vs : List Value} {acc : List BagEntry},
      eval_list O.lowA P true m env (pairArgs ps) = .Ok vs →
      ArgsHaveTypes O P env vs (pairTys t .IntegerType ps) →
      (∀ x ∈ pairKeys vs, x ∈ L) → (∀ x ∈ bag_elems acc, x ∈ L) → BagGood O P env t acc →
      ∃ zs, eval_bag_entries O.lowA P true m env acc ps = .Ok zs ∧ BagGood O P env t zs ∧
        ∀ x ∈ bag_elems zs, x ∈ L
  | [], _, acc, _, _, _, hacc, hg => ⟨acc, by rw [eval_bag_entries], hg, hacc⟩
  | .ExprPair k c :: ps, _, acc, hev, hts, hkL, hacc, hg => by
    obtain ⟨a, vs1, rfl, hka, hev1⟩ := eval_list_cons_ok hev
    obtain ⟨b, vs2, rfl, hcb, hev2⟩ := eval_list_cons_ok hev1
    cases hts with
    | cons hat hts =>
      cases hts with
      | cons hbi hts =>
        obtain ⟨n, rfl⟩ := hasType_int.mp hbi
        have haL : a ∈ L := hkL a (by simp [pairKeys])
        rw [eval_bag_entries, hka]
        dsimp only
        rw [eval_int, hcb]
        dsimp only
        obtain ⟨ys, hys, hyg, hyk⟩ :=
          bag_set_good hO (n := n) (fun x hx => hE x (hacc x hx) a haL) hg hat
        rw [hys]
        dsimp only
        refine eval_bag_entries_good hO hE hev2 hts (fun x hx => hkL x (by simp [pairKeys, hx]))
          (fun x hx => ?_) hyg
        rcases hyk x hx with rfl | h
        · exact haL
        · exact hacc x h

section
variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- A finite map of keys of a type and values of a type, with a default value. -/
theorem Typed.finiteMap (hO : O.Sound) (hV : Equivalent.RespectsValues O) {ps : List ExprPair}
    {d : Expr} {t u : Ty}
    (hp : ∀ k v, ExprPair.ExprPair k v ∈ ps → Typed O P S C Φ Γ k t ∧ Typed O P S C Φ Γ v u)
    (hd : Typed O P S C Φ Γ d u)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.FiniteMap ps d t u) (.MapType t u) :=
  .op (args := d :: pairArgs ps) (As := u :: pairTys t u ps)
    (by simp [pairArgs_length (t := t) (u := u)])
    (fun a A h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | h
      · exact hd
      · obtain ⟨k, v, hm, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mem_zip_pairs h
        · exact (hp _ _ hm).1
        · exact (hp _ _ hm).2)
    fun env hs' hφ vs hvs hts => by
    obtain ⟨dv, vs', rfl, hdv, hvs'⟩ := evalsList_cons_inv hvs
    cases hts with
    | cons hdu hts =>
      obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (pairKeys_types hts)
      obtain ⟨n1, h1⟩ := hdv
      obtain ⟨n2, h2⟩ := hvs'
      obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m, n1 ≤ m ∧ n2 ≤ m ∧ N ≤ m :=
        ⟨Max.max (Max.max n1 n2) N, by omega, by omega, by omega⟩
      have hEm := hN m hm3
      obtain ⟨zs, hzs, hzg, hzk⟩ := eval_map_entries_good hO hEm (acc := [])
        (eval_list_mono hO hm2 h2) hts (fun x hx => hx) (fun x hx => by simp [map_keys] at hx)
        ⟨fun _ _ h => (by cases h), by simp [map_keys]⟩
      refine ⟨.MapV (O.resolve (env_types env) t) (O.resolve (env_types env) u) zs dv,
        ⟨m, ?_⟩, (hasType_map hO hV).mpr ⟨_, _, zs, dv, rfl, rfl, rfl, hdu, hzg.1,
          distinct_of_nodup hO (fun u hu => hcL u (hzk u hu)) (hEm.sub hzk) hzg.2⟩⟩
      rw [eval, hzs]
      dsimp only
      rw [eval_mono hO hm1 h1]
      rfl

/-- A finite bag of elements of a type, with integer counts. -/
theorem Typed.finiteBag (hO : O.Sound) (hV : Equivalent.RespectsValues O) {ps : List ExprPair}
    {t : Ty}
    (hp : ∀ k c, ExprPair.ExprPair k c ∈ ps →
      Typed O P S C Φ Γ k t ∧ Typed O P S C Φ Γ c .IntegerType)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.FiniteBag ps t) (.BagType t) :=
  .op (args := pairArgs ps) (As := pairTys t .IntegerType ps)
    (pairArgs_length ps)
    (fun a A h => by
      obtain ⟨k, v, hm, (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)⟩ := mem_zip_pairs h
      · exact (hp _ _ hm).1
      · exact (hp _ _ hm).2)
    fun env hs' hφ vs hvs hts => by
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (pairKeys_types hts)
    obtain ⟨n, hn⟩ := hvs
    have hEm := hN (Max.max n N) (by omega)
    obtain ⟨zs, hzs, hzg, hzk⟩ := eval_bag_entries_good hO hEm (acc := [])
      (eval_list_mono hO (by omega) hn) hts (fun x hx => hx)
      (fun x hx => by simp [bag_elems] at hx) ⟨fun _ _ h => (by cases h), by simp [bag_elems]⟩
    refine ⟨.BagV (O.resolve (env_types env) t) zs, ⟨Max.max n N, ?_⟩,
      (hasType_bag hO hV).mpr ⟨_, zs, rfl, rfl, hzg.1,
        distinct_of_nodup hO (fun u hu => hcL u (hzk u hu)) (hEm.sub hzk) hzg.2⟩⟩
    rw [eval, hzs]
    rfl

end

end

end Stainless.Typing
