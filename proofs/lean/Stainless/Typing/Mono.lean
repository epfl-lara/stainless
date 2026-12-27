/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Semantics

/-!
# Fuel monotonicity of Stainless's evaluator

With more fuel, `eval` (`Stainless/Semantics.lean`, generated from `proofs/semantics.md`) gives
the same result unless it ran out of fuel (`eval_mono_all`), in every program, for a sound
oracle. This follows Inox's proof (`inox/proofs/lean/Inox/MonoAll.lean`), with the cases of
Stainless's own expressions: pattern matching, arrays and `choose`. Values are compared at the
fuel of the evaluation, so the comparison is monotone too, arrays included (`le_value_eq`).
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- `r'` is `r`, unless `r` is `OutOfFuel`: what a result becomes with more fuel. -/
def Le {α : Type} (r r' : Result α) : Prop := r = .OutOfFuel ∨ r' = r

theorem Le.ok {α : Type} {r r' : Result α} {v : α} (h : Le r r') (e : r = .Ok v) :
    r' = .Ok v := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.stuck {α : Type} {r r' : Result α} (h : Le r r') (e : r = .Stuck) : r' = .Stuck := by
  rcases h with h | h <;> subst e <;> first | exact h | cases h

theorem Le.refl {α : Type} (r : Result α) : Le r r := Or.inr rfl

macro "le_step " h:term : tactic => `(tactic| (split <;> rename_i heq <;> first
  | exact Or.inl rfl
  | (rw [Le.ok $h heq]; dsimp only)
  | (rw [Le.stuck $h heq]; exact Le.refl _)))


section
variable {O : Oracle} {P : Program} {g : Bool} {n m : Int}

theorem le_bool {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_bool O P g n env e) (eval_bool O P g m env e) := by
  rw [eval_bool, eval_bool]
  le_step h
  exact Le.refl _

theorem le_set {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_set O P g n env e) (eval_set O P g m env e) := by
  rw [eval_set, eval_set]
  le_step h
  exact Le.refl _

theorem le_list {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_list O P g n env es) (eval_list O P g m env es) := by
  induction es with
  | nil => rw [eval_list, eval_list]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_list, eval_list]
    le_step (h e List.mem_cons_self)
    le_step (ih fun a ha => h a (List.mem_cons_of_mem _ ha))
    exact Le.refl _

theorem le_and {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_and O P g n env es) (eval_and O P g m env es) := by
  induction es with
  | nil => rw [eval_and, eval_and]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_and, eval_and]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_or {env : Env} {es : List Expr}
    (h : ∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) :
    Le (eval_or O P g n env es) (eval_or O P g m env es) := by
  induction es with
  | nil => rw [eval_or, eval_or]; exact Le.refl _
  | cons e rest ih =>
    rw [eval_or, eval_or]
    le_step (le_bool (h e List.mem_cons_self))
    split
    · exact Le.refl _
    · exact ih fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem call_zero (h : n ≤ 0) (f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) := by
  rw [call, dite_eq_left_of_eq_true (eq_true h)]; exact Or.inl rfl

theorem le_int {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_int O P g n env e) (eval_int O P g m env e) := by
  rw [eval_int, eval_int]; le_step h; exact Le.refl _

theorem le_rm {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_rm O P g n env e) (eval_rm O P g m env e) := by
  rw [eval_rm, eval_rm]; le_step h; exact Le.refl _

theorem le_string {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_string O P g n env e) (eval_string O P g m env e) := by
  rw [eval_string, eval_string]; le_step h; exact Le.refl _

theorem le_bag {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_bag O P g n env e) (eval_bag O P g m env e) := by
  rw [eval_bag, eval_bag]; le_step h; exact Le.refl _

theorem le_eval_list {env : Env} :
    ∀ {es : List Expr}, (∀ a ∈ es, Le (eval O P g n env a) (eval O P g m env a)) →
      Le (eval_list O P g n env es) (eval_list O P g m env es) :=
  fun h => le_list h

/-! ## Fuel monotonicity of the comparison of values

The equality of values compares the values of a sort with an equality by calling it at the fuel
of the evaluation, so it is monotone in the fuel where calls are. -/

/-- `value_eq` at the fuels `n` and `m` of the values `a` and `b`. -/
def VeLe (O : Oracle) (P : Program) (n m : Int) (a b : Value) : Prop :=
  Le (O.value_eq P n a b) (O.value_eq P m a b)

/-- A value that `map_get` gives: the default or the value of an entry. -/
def MapVal (xs : List MapEntry) (d a : Value) : Prop := a = d ∨ ∃ x, MapEntry.MapEntry x a ∈ xs

theorem map_get_val (hO : O.SoundRest) {fuel : Int} {k d a : Value} :
    ∀ {xs : List MapEntry}, O.map_get P fuel xs k d = .Ok a → MapVal xs d a
  | [], h => by rw [hO.map_get] at h; cases h; exact .inl rfl
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get] at h
    dsimp only at h
    split at h
    · split at h
      · cases h; exact .inr ⟨x, List.mem_cons_self⟩
      · rcases map_get_val hO h with h | ⟨y, hy⟩
        · exact .inl h
        · exact .inr ⟨y, List.mem_cons_of_mem _ hy⟩
    · cases h
    · cases h

theorem le_values_eq (hO : O.SoundRest) : ∀ {xs ys : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m x y) → Le (O.values_eq P n xs ys) (O.values_eq P m xs ys)
  | [], ys, _ => by rw [hO.values_eq P n, hO.values_eq P m]; exact Le.refl _
  | _ :: _, [], _ => by rw [hO.values_eq P n, hO.values_eq P m]; exact Le.refl _
  | x :: xr, y :: yr, h => by
    rw [hO.values_eq P n, hO.values_eq P m]
    dsimp only
    le_step (h x List.mem_cons_self y List.mem_cons_self)
    split
    · exact le_values_eq hO fun a ha b hb =>
        h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    · exact Le.refl _

theorem le_set_contains (hO : O.SoundRest) {v : Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, VeLe O P n m x v) → Le (O.set_contains P n xs v) (O.set_contains P m xs v)
  | [], _ => by rw [hO.set_contains P n, hO.set_contains P m]; exact Le.refl _
  | x :: rest, h => by
    rw [hO.set_contains P n, hO.set_contains P m]
    dsimp only
    le_step (h x List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_set_contains hO fun a ha => h a (List.mem_cons_of_mem _ ha)

theorem le_subset (hO : O.SoundRest) {ys : List Value} : ∀ {xs : List Value},
    (∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m y x) → Le (O.subset P n xs ys) (O.subset P m xs ys)
  | [], _ => by rw [hO.subset P n, hO.subset P m]; exact Le.refl _
  | x :: rest, h => by
    rw [hO.subset P n, hO.subset P m]
    dsimp only
    le_step (le_set_contains hO fun y hy => h x List.mem_cons_self y hy)
    split
    · exact le_subset hO fun a ha => h a (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_bag_get (hO : O.SoundRest) {v : Value} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → VeLe O P n m x v) →
    Le (O.bag_get P n xs v) (O.bag_get P m xs v)
  | [], _ => by rw [hO.bag_get P n, hO.bag_get P m]; exact Le.refl _
  | .BagEntry x k :: rest, h => by
    rw [hO.bag_get P n, hO.bag_get P m]
    dsimp only
    le_step (h x k List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_bag_get hO fun a j ha => h a j (List.mem_cons_of_mem _ ha)

theorem le_sub_bag (hO : O.SoundRest) {ys : List BagEntry} : ∀ {xs : List BagEntry},
    (∀ x k, BagEntry.BagEntry x k ∈ xs → ∀ y j, BagEntry.BagEntry y j ∈ ys → VeLe O P n m y x) →
    Le (O.sub_bag P n xs ys) (O.sub_bag P m xs ys)
  | [], _ => by rw [hO.sub_bag P n, hO.sub_bag P m]; exact Le.refl _
  | .BagEntry x k :: rest, h => by
    rw [hO.sub_bag P n, hO.sub_bag P m]
    dsimp only
    le_step (le_bag_get hO fun y j hy => h x k List.mem_cons_self y j hy)
    split
    · exact le_sub_bag hO fun a i ha => h a i (List.mem_cons_of_mem _ ha)
    · exact Le.refl _

theorem le_map_get (hO : O.SoundRest) {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x v, MapEntry.MapEntry x v ∈ xs → VeLe O P n m x k) →
    Le (O.map_get P n xs k d) (O.map_get P m xs k d)
  | [], _ => by rw [hO.map_get P n, hO.map_get P m]; exact Le.refl _
  | .MapEntry x v :: rest, h => by
    rw [hO.map_get P n, hO.map_get P m]
    dsimp only
    le_step (h x v List.mem_cons_self)
    split
    · exact Le.refl _
    · exact le_map_get hO fun a w ha => h a w (List.mem_cons_of_mem _ ha)

theorem le_same_entries (hO : O.SoundRest) {ks0 xs ys : List MapEntry} {d e : Value}
    (hx : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ xs → VeLe O P n m x k)
    (hy : ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ ys → VeLe O P n m x k)
    (hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b) : ∀ {ks : List MapEntry},
    (∀ k w, MapEntry.MapEntry k w ∈ ks → MapEntry.MapEntry k w ∈ ks0) →
    Le (O.same_entries P n ks xs d ys e) (O.same_entries P m ks xs d ys e)
  | [], _ => by rw [hO.same_entries P n, hO.same_entries P m]; exact Le.refl _
  | .MapEntry k w :: rest, hk => by
    rw [hO.same_entries P n, hO.same_entries P m]
    dsimp only
    have hk0 := hk k w List.mem_cons_self
    split
    · rename_i a ha
      rw [(le_map_get (d := d) hO (hx k w hk0)).ok ha]
      dsimp only
      split
      · rename_i b hb
        rw [(le_map_get (d := e) hO (hy k w hk0)).ok hb]
        dsimp only
        le_step (hv a b (map_get_val hO ha) (map_get_val hO hb))
        le_step (le_same_entries hO hx hy hv fun k' w' h' => hk k' w' (List.mem_cons_of_mem _ h'))
        exact Le.refl _
      · rename_i hb
        rw [(le_map_get (d := e) hO (hy k w hk0)).stuck hb]; exact Le.refl _
      · exact Or.inl rfl
    · rename_i ha
      rw [(le_map_get (d := d) hO (hx k w hk0)).stuck ha]; exact Le.refl _
    · exact Or.inl rfl

theorem sizeOf_mem_lt {α : Type} [SizeOf α] {x : α} {xs : List α} (h : x ∈ xs) :
    sizeOf x < sizeOf xs := List.sizeOf_lt_of_mem h

theorem mem_append_entries {e : MapEntry} : ∀ {xs ys : List MapEntry},
    e ∈ append_entries xs ys ↔ e ∈ xs ∨ e ∈ ys
  | [], ys => by simp [append_entries]
  | x :: xs, ys => by
    simp only [append_entries, List.mem_cons, mem_append_entries (xs := xs) (ys := ys)]
    exact or_assoc.symm

theorem append_key_lt {xs ys : List MapEntry} {N : Nat} (hx : sizeOf xs < N) (hy : sizeOf ys < N)
    {k w : Value} (hm : MapEntry.MapEntry k w ∈ append_entries xs ys) : sizeOf k < N := by
  rcases mem_append_entries.mp hm with h | h <;>
  · have := List.sizeOf_lt_of_mem h
    simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega

theorem cmp_keys_step {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ k :: acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es := by
  rcases hx with hx | ⟨w', hw⟩
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact .inr ⟨w, List.mem_cons_self⟩
    · exact .inl hx
  · exact .inr ⟨w', List.mem_cons_of_mem _ hw⟩

theorem cmp_keys_tail {es : List MapEntry} {acc : List Value} {k w : Value} {x : Value}
    (hx : x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) :
    x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ MapEntry.MapEntry k w :: es :=
  hx.imp_right fun ⟨w', hw⟩ => ⟨w', List.mem_cons_of_mem _ hw⟩

theorem le_distinct_keys (hO : O.SoundRest) : ∀ {es : List MapEntry} {acc : List Value},
    (∀ k w, MapEntry.MapEntry k w ∈ es → ∀ x, (x ∈ acc ∨ ∃ w', MapEntry.MapEntry x w' ∈ es) →
      VeLe O P n m x k) →
    Le (distinct_keys O P n acc es) (distinct_keys O P m acc es)
  | [], _, _ => by simp only [distinct_keys]; exact Le.refl _
  | .MapEntry k w :: rest, acc, h => by
    simp only [distinct_keys]
    le_step (le_set_contains hO fun x hx => h k w List.mem_cons_self x (.inl hx))
    split
    · exact le_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_tail hx)
    · le_step (le_distinct_keys hO fun k' w' hk' x hx =>
        h k' w' (List.mem_cons_of_mem _ hk') x (cmp_keys_step hx))
      exact Le.refl _

/-- Whether the keys of two maps cover their type is monotone in the fuel where the comparisons
of their keys are. -/
theorem le_keys_cover (hO : O.SoundRest) {t : Ty} {xs ys : List MapEntry}
    (h : ∀ k w, MapEntry.MapEntry k w ∈ append_entries xs ys → ∀ x w',
      MapEntry.MapEntry x w' ∈ append_entries xs ys → VeLe O P n m x k) :
    Le (keys_cover O P n t xs ys) (keys_cover O P m t xs ys) := by
  simp only [keys_cover]
  split
  · exact Le.refl _
  · le_step (le_distinct_keys hO fun k w hk x hx => by
      rcases hx with hx | ⟨w', hw⟩
      · cases hx
      · exact h k w hk x w' hw)
    exact Le.refl _

/-- The equality of values is monotone in the fuel where calls are. -/
theorem le_value_eq (hO : O.SoundRest)
    (hcall : ∀ c f, sort_equality P c = some f →
      ∀ tps tenv vs, Le (call O P false n f tps tenv vs) (call O P false m f tps tenv vs)) :
    ∀ N : Nat, ∀ a b : Value, sizeOf a < N → sizeOf b < N → VeLe O P n m a b
  | 0, _, _, h, _ => absurd h (Nat.not_lt_zero _)
  | N + 1, a, b, hs, hs' => by
    have ih := le_value_eq hO hcall N
    unfold VeLe
    rw [hO.value_eq P n a b, hO.value_eq P m a b]
    cases a with
    | TupleV xs =>
      cases b with
      | TupleV ys =>
        dsimp only
        simp only [Value.TupleV.sizeOf_spec] at hs hs'
        exact le_values_eq hO fun x hx y hy =>
          ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
      | _ => exact Le.refl _
    | SetV A xs =>
      cases b with
      | SetV B ys =>
        dsimp only
        simp only [Value.SetV.sizeOf_spec] at hs hs'
        have h1 : ∀ x ∈ xs, ∀ y ∈ ys, VeLe O P n m y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        have h2 : ∀ x ∈ ys, ∀ y ∈ xs, VeLe O P n m y x := fun x hx y hy =>
          ih y x (by have := sizeOf_mem_lt hy; omega) (by have := sizeOf_mem_lt hx; omega)
        le_step (le_subset hO h1)
        split
        · exact le_subset hO h2
        · exact Le.refl _
      | _ => exact Le.refl _
    | BagV A xs =>
      cases b with
      | BagV B ys =>
        dsimp only
        simp only [Value.BagV.sizeOf_spec] at hs hs'
        have hk : ∀ {zs : List BagEntry} {x : Value} {k : Int}, BagEntry.BagEntry x k ∈ zs →
            sizeOf x < sizeOf zs := by
          intro zs x k h
          have := sizeOf_mem_lt h
          simp only [BagEntry.BagEntry.sizeOf_spec] at this; omega
        le_step (le_sub_bag hO fun x k hx y j hy =>
          ih y x (by have := hk hy; omega) (by have := hk hx; omega))
        split
        · exact le_sub_bag hO fun x k hx y j hy =>
            ih y x (by have := hk hy; omega) (by have := hk hx; omega)
        · exact Le.refl _
      | _ => exact Le.refl _
    | MapV A B xs d =>
      cases b with
      | MapV C D ys e =>
        dsimp only
        simp only [Value.MapV.sizeOf_spec] at hs hs'
        have hval : ∀ {zs : List MapEntry} {z w : Value}, MapVal zs z w →
            sizeOf w ≤ sizeOf z + sizeOf zs := by
          intro zs z w h
          rcases h with rfl | ⟨x, hx⟩
          · omega
          · have := sizeOf_mem_lt hx
            simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        have hkey : ∀ {zs : List MapEntry} {x v : Value}, MapEntry.MapEntry x v ∈ zs →
            sizeOf x < sizeOf zs := by
          intro zs x v h
          have := sizeOf_mem_lt h
          simp only [MapEntry.MapEntry.sizeOf_spec] at this; omega
        le_step (ih d e (by omega) (by omega))
        split
        · have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b :=
            fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
          have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
              (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
              ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
              VeLe O P n m x k :=
            fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
          have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
            fun k w h => by have := hkey h; omega
          have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
            fun k w h => by have := hkey h; omega
          le_step (le_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) fun _ _ h => h)
          split
          · exact le_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) fun _ _ h => h
          · exact Le.refl _
        · le_step (le_keys_cover hO fun y w hy x v hx =>
            ih x y (append_key_lt (N := N) (by omega) (by omega) hx)
              (append_key_lt (N := N) (by omega) (by omega) hy))
          split
          · have hv : ∀ a b, MapVal xs d a → MapVal ys e b → VeLe O P n m a b :=
              fun a b ha hb => ih a b (by have := hval ha; omega) (by have := hval hb; omega)
            have hk : ∀ {ks0 zs : List MapEntry}, (∀ k w, MapEntry.MapEntry k w ∈ ks0 → sizeOf k < N) →
                (∀ x v, MapEntry.MapEntry x v ∈ zs → sizeOf x < N) →
                ∀ k w, MapEntry.MapEntry k w ∈ ks0 → ∀ x v, MapEntry.MapEntry x v ∈ zs →
                VeLe O P n m x k :=
              fun hks hzs k w hk x v hxv => ih x k (hzs x v hxv) (hks k w hk)
            have hxs : ∀ k w, MapEntry.MapEntry k w ∈ xs → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            have hys : ∀ k w, MapEntry.MapEntry k w ∈ ys → sizeOf k < N :=
              fun k w h => by have := hkey h; omega
            le_step (le_same_entries hO (hk hxs hxs) (hk hxs hys) hv (ks := xs) fun _ _ h => h)
            split
            · exact le_same_entries hO (hk hys hxs) (hk hys hys) hv (ks := ys) fun _ _ h => h
            · exact Le.refl _
          · exact Le.refl _
      | _ => exact Le.refl _
    | ArrayV xs =>
      cases b with
      | ArrayV ys =>
        dsimp only
        simp only [Value.ArrayV.sizeOf_spec] at hs hs'
        exact le_values_eq hO fun x hx y hy =>
          ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
      | _ => exact Le.refl _
    | ADTV c tps xs =>
      cases b with
      | ADTV d tps' ys =>
        dsimp only
        simp only [Value.ADTV.sizeOf_spec] at hs hs'
        split
        · rename_i hse
          rcases xs with _ | ⟨x, _ | ⟨x', xs'⟩⟩ <;> rcases ys with _ | ⟨y, _ | ⟨y', ys'⟩⟩ <;>
            (try dsimp only) <;> first
            | exact Le.refl _
            | (le_step (hcall _ _ hse _ _ _)
               exact Le.refl _)
        · split
          · exact le_values_eq hO fun x hx y hy =>
              ih x y (by have := sizeOf_mem_lt hx; omega) (by have := sizeOf_mem_lt hy; omega)
          · exact Le.refl _
      | _ => exact Le.refl _
    | _ => exact Le.refl _

/-- `le_value_eq` of all values. -/
theorem le_value_eq' (hO : O.SoundRest)
    (hcall : ∀ f tps tenv vs, Le (call O P false n f tps tenv vs) (call O P false m f tps tenv vs))
    (a b : Value) : VeLe O P n m a b :=
  le_value_eq hO (fun _ _ _ => hcall _) (sizeOf a + sizeOf b + 1) a b (by omega) (by omega)

section
variable (hO : O.SoundRest) (hve : ∀ a b, VeLe O P n m a b)
include hO hve

theorem le_set_insert {xs : List Value} {v : Value} :
    Le (set_insert O P n xs v) (set_insert O P m xs v) := by
  rw [set_insert, set_insert]
  split
  · exact Le.refl _
  le_step (le_set_contains (xs := without_functions xs) hO fun x _ => hve x v)
  exact Le.refl _

theorem le_set_insert_all : ∀ {xs vs : List Value},
    Le (set_insert_all O P n xs vs) (set_insert_all O P m xs vs)
  | _, [] => by rw [set_insert_all, set_insert_all]; exact Le.refl _
  | xs, v :: rest => by
    rw [set_insert_all, set_insert_all]
    le_step (le_set_insert hO hve (xs := xs) (v := v))
    exact le_set_insert_all

theorem le_set_filter {ys : List Value} {keep : Bool} : ∀ {xs : List Value},
    Le (set_filter O P n xs ys keep) (set_filter O P m xs ys keep)
  | [] => by rw [set_filter, set_filter]; exact Le.refl _
  | x :: rest => by
    rw [set_filter, set_filter]
    le_step (le_set_contains hO fun y _ => hve y x)
    le_step (le_set_filter (xs := rest))
    exact Le.refl _

theorem le_subset' {xs ys : List Value} : Le (O.subset P n xs ys) (O.subset P m xs ys) :=
  le_subset hO fun _ _ _ _ => hve _ _

theorem le_set_contains' {xs : List Value} {v : Value} :
    Le (O.set_contains P n xs v) (O.set_contains P m xs v) :=
  le_set_contains hO fun _ _ => hve _ _

theorem le_map_get' {xs : List MapEntry} {k d : Value} :
    Le (O.map_get P n xs k d) (O.map_get P m xs k d) :=
  le_map_get hO fun _ _ _ => hve _ _

theorem le_map_remove {k : Value} : ∀ {xs : List MapEntry},
    Le (map_remove O P n xs k) (map_remove O P m xs k)
  | [] => by rw [map_remove, map_remove]; exact Le.refl _
  | .MapEntry x v :: rest => by
    rw [map_remove, map_remove]
    le_step (hve x k)
    split
    · exact le_map_remove (xs := rest)
    · le_step (le_map_remove (xs := rest)); exact Le.refl _

theorem le_map_put {xs : List MapEntry} {k v : Value} :
    Le (map_put O P n xs k v) (map_put O P m xs k v) := by
  rw [map_put, map_put]
  le_step (le_map_remove hO hve (xs := xs) (k := k))
  exact Le.refl _

theorem le_bag_get' {xs : List BagEntry} {v : Value} :
    Le (O.bag_get P n xs v) (O.bag_get P m xs v) :=
  le_bag_get hO fun _ _ _ => hve _ _

theorem le_sub_bag' {xs ys : List BagEntry} : Le (O.sub_bag P n xs ys) (O.sub_bag P m xs ys) :=
  le_sub_bag hO fun _ _ _ _ _ _ => hve _ _

theorem le_bag_remove {v : Value} : ∀ {xs : List BagEntry},
    Le (bag_remove O P n xs v) (bag_remove O P m xs v)
  | [] => by rw [bag_remove, bag_remove]; exact Le.refl _
  | .BagEntry x k :: rest => by
    rw [bag_remove, bag_remove]
    le_step (hve x v)
    split
    · exact le_bag_remove (xs := rest)
    · le_step (le_bag_remove (xs := rest)); exact Le.refl _

theorem le_bag_set {xs : List BagEntry} {v : Value} {k : Int} :
    Le (bag_set O P n xs v k) (bag_set O P m xs v k) := by
  rw [bag_set, bag_set]
  le_step (le_bag_remove hO hve (xs := xs) (v := v))
  exact Le.refl _

theorem le_bag_merge {op : BagOp} {ys : List BagEntry} : ∀ {acc xs : List BagEntry},
    Le (bag_merge O P n op acc xs ys) (bag_merge O P m op acc xs ys)
  | _, [] => by rw [bag_merge, bag_merge]; exact Le.refl _
  | acc, .BagEntry x k :: rest => by
    rw [bag_merge, bag_merge]
    le_step (le_bag_get' hO hve (xs := ys) (v := x))
    le_step (le_bag_set hO hve (xs := acc) (v := x))
    exact le_bag_merge

theorem le_bag_add_all : ∀ {acc xs : List BagEntry},
    Le (bag_add_all O P n acc xs) (bag_add_all O P m acc xs)
  | _, [] => by rw [bag_add_all, bag_add_all]; exact Le.refl _
  | acc, .BagEntry x k :: rest => by
    rw [bag_add_all, bag_add_all]
    le_step (le_bag_get' hO hve (xs := acc) (v := x))
    le_step (le_bag_set hO hve (xs := acc) (v := x))
    exact le_bag_add_all

theorem le_map_without {ks : List Value} : ∀ {xs : List MapEntry},
    Le (map_without O P n xs ks) (map_without O P m xs ks)
  | [] => by rw [map_without, map_without]; exact Le.refl _
  | .MapEntry k v :: rest => by
    rw [map_without, map_without]
    le_step (le_set_contains' hO hve (xs := ks) (v := k))
    le_step (le_map_without (xs := rest))
    exact Le.refl _

theorem le_map_take {xs : List MapEntry} {d : Value} : ∀ {acc : List MapEntry} {ks : List Value},
    Le (map_take O P n acc ks xs d) (map_take O P m acc ks xs d)
  | _, [] => by rw [map_take, map_take]; exact Le.refl _
  | acc, k :: rest => by
    rw [map_take, map_take]
    le_step (le_map_get' hO hve (xs := xs) (k := k) (d := d))
    le_step (le_map_put hO hve (xs := acc) (k := k))
    exact le_map_take

theorem le_distinct_values : ∀ {xs : List Value},
    Le (distinct_values O P n xs) (distinct_values O P m xs)
  | [] => by rw [distinct_values, distinct_values]; exact Le.refl _
  | x :: rest => by
    rw [distinct_values, distinct_values]
    by_cases hc : contains_function x = true
    · rw [dif_pos hc, dif_pos hc]; exact le_distinct_values
    · rw [dif_neg hc, dif_neg hc]
      le_step (le_set_contains' hO hve (xs := without_functions rest) (v := x))
      split
      · exact Le.refl _
      · exact le_distinct_values


end

theorem le_bag_entries (hO : O.SoundRest) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List BagEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P g n env k) (eval O P g m env k) ∧ Le (eval O P g n env c) (eval O P g m env c)) →
      Le (eval_bag_entries O P g n env acc es) (eval_bag_entries O P g m env acc es)
  | [], acc, _ => by rw [eval_bag_entries, eval_bag_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_bag_entries, eval_bag_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step (le_int h1.2)
    le_step (le_bag_set hO hve)
    exact le_bag_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_map_entries (hO : O.SoundRest) (hve : ∀ a b, VeLe O P n m a b) {env : Env} :
    ∀ {es : List ExprPair} (acc : List MapEntry),
      (∀ k c, ExprPair.ExprPair k c ∈ es →
        Le (eval O P g n env k) (eval O P g m env k) ∧ Le (eval O P g n env c) (eval O P g m env c)) →
      Le (eval_map_entries O P g n env acc es) (eval_map_entries O P g m env acc es)
  | [], acc, _ => by rw [eval_map_entries, eval_map_entries]; exact Le.refl _
  | .ExprPair k c :: rest, acc, h => by
    rw [eval_map_entries, eval_map_entries]
    have h1 := h k c List.mem_cons_self
    le_step h1.1
    le_step h1.2
    le_step (le_map_put hO hve)
    exact le_map_entries hO hve _ fun k c hm => h k c (List.mem_cons_of_mem _ hm)

theorem le_call_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e))
    (f tps tenv vs) : Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) := by
  by_cases h0 : n ≤ 0
  · exact call_zero h0 _ _ _ _
  have h1 : ¬m ≤ 0 := by omega
  cases P with
  | Program fs cs ss is eq _ =>
    rw [call, call, dite_eq_right_of_eq_false (eq_false h0),
      dite_eq_right_of_eq_false (eq_false h1)]
    dsimp only
    split
    · rename_i fd _
      obtain ⟨g, tparams, params, body⟩ := fd
      dsimp only
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
    · exact Le.refl _
    · exact Le.refl _

theorem le_apply_of (hnm : n ≤ m)
    (hpred : 0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e))
    (f : Value) (vs : List Value) : Le (apply O P g n f vs) (apply O P g m f vs) := by
  unfold apply
  split
  · by_cases h0 : n ≤ 0
    · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
    · rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega))]
      split
      · exact hpred (by omega) _ _
      · exact Le.refl _
      · exact Le.refl _
  · exact Le.refl _

theorem le_array {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_array O P g n env e) (eval_array O P g m env e) := by
  rw [eval_array, eval_array]; le_step h; exact Le.refl _

theorem le_index {env : Env} {e : Expr} (h : Le (eval O P g n env e) (eval O P g m env e)) :
    Le (eval_index O P g n env e) (eval_index O P g m env e) := by
  rw [eval_index, eval_index]; le_step h; exact Le.refl _

theorem le_entries {env : Env} :
    ∀ {es : List ArrayEntry}, (∀ i e, ArrayEntry.ArrayEntry i e ∈ es →
      Le (eval O P g n env e) (eval O P g m env e)) →
      Le (eval_entries O P g n env es) (eval_entries O P g m env es)
  | [], _ => by rw [eval_entries, eval_entries]; exact Le.refl _
  | .ArrayEntry i e :: rest, h => by
    rw [eval_entries, eval_entries]
    le_step (h i e List.mem_cons_self)
    le_step (le_entries fun i e hm => h i e (List.mem_cons_of_mem _ hm))
    exact Le.refl _

set_option maxHeartbeats 1000000 in
/-- Monotonicity of pattern matching, for the patterns whose expressions are smaller than `s`. -/
theorem le_patterns_k (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P g n env e) (eval O P g m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs))
    (hve : ∀ a b, VeLe O P n m a b) :
    ∀ k : Nat,
    (∀ p : Pattern, sizeOf p < k → sizeOf p < s → ∀ env v,
      Le (match_pattern O P g n env v p) (match_pattern O P g m env v p)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env v,
      Le (match_any O P g n env v ps) (match_any O P g m env v ps)) ∧
    (∀ ps : List Pattern, sizeOf ps < k → sizeOf ps < s → ∀ env vs,
      Le (match_patterns O P g n env vs ps) (match_patterns O P g m env vs ps))
  | 0 => ⟨fun _ h => absurd h (by omega), fun _ h => absurd h (by omega),
      fun _ h => absurd h (by omega)⟩
  | k + 1 => by
    obtain ⟨hp, ha, hps⟩ := le_patterns_k s ih hcall hve k
    refine ⟨fun p hk hs env v => ?_, fun ps hk hs env v => ?_, fun ps hk hs env vs => ?_⟩
    · cases p <;> simp only [Pattern.WildcardPattern.sizeOf_spec, Pattern.ADTPattern.sizeOf_spec,
        Pattern.TuplePattern.sizeOf_spec, Pattern.LiteralPattern.sizeOf_spec,
        Pattern.AlternativePattern.sizeOf_spec, Pattern.RefinementPattern.sizeOf_spec,
        Pattern.UnapplyPattern.sizeOf_spec] at hk hs <;>
        rw [match_pattern.eq_def, match_pattern.eq_def] <;> (try dsimp only) <;>
        repeat' (first
          | exact Le.refl _
          | exact Or.inl rfl
          | le_step (hps _ (by omega) (by omega) _ _)
          | le_step (ha _ (by omega) (by omega) _ _)
          | le_step (hp _ (by omega) (by omega) _ _)
          | le_step (ih _ (by omega) _)
          | le_step (le_bool (ih _ (by omega) _))
          | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
          | le_step (hcall _ _ _ _)
          | le_step (hve _ _)
          | (split <;> rename_i hc <;> first
              | (rw [dif_pos hc]) | (rw [dif_neg hc]) | (rw [if_pos hc]) | (rw [if_neg hc]) | skip))
    · cases ps with
      | nil => rw [match_any, match_any]; exact Le.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_any, match_any]
        le_step (hp p (by omega) (by omega) env v)
        split
        · exact ha rest (by omega) (by omega) env v
        · exact Le.refl _
    · cases ps with
      | nil => rw [match_patterns.eq_def, match_patterns.eq_def]; exact Le.refl _
      | cons p rest =>
        simp only [List.cons.sizeOf_spec] at hk hs
        rw [match_patterns.eq_def, match_patterns.eq_def]; dsimp only
        split
        · exact Le.refl _
        · le_step (hp p (by omega) (by omega) env _)
          split
          · exact Le.refl _
          · le_step (hps rest (by omega) (by omega) env _)
            exact Le.refl _

theorem le_pattern (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P g n env e) (eval O P g m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs))
    (hve : ∀ a b, VeLe O P n m a b) (p : Pattern) (hs : sizeOf p < s) (env : Env) (v : Value) :
    Le (match_pattern O P g n env v p) (match_pattern O P g m env v p) :=
  (le_patterns_k s ih hcall hve (sizeOf p + 1)).1 p (by omega) hs env v

theorem le_cases (s : Nat)
    (ih : ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P g n env e) (eval O P g m env e))
    (hcall : ∀ f tps tenv vs, Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs))
    (hve : ∀ a b, VeLe O P n m a b) {none none' : Result Value} (hnone : Le none none') :
    ∀ (cs : List MatchCase), sizeOf cs < s → ∀ env v,
      Le (eval_cases O P g n env v cs none) (eval_cases O P g m env v cs none')
  | [], _, env, v => by rw [eval_cases, eval_cases]; exact hnone
  | .MatchCase pat gd rhs :: rest, hs, env, v => by
    simp only [List.cons.sizeOf_spec, MatchCase.MatchCase.sizeOf_spec] at hs
    rw [eval_cases, eval_cases]
    le_step (le_pattern s ih hcall hve pat (by omega) env v)
    split
    · exact le_cases s ih hcall hve hnone rest (by omega) env v
    · split
      cases gd with
      | none => exact ih rhs (by omega) _
      | some g =>
        simp only [Option.some.sizeOf_spec] at hs
        dsimp only
        le_step (le_bool (ih g (by omega) _))
        split
        · exact ih rhs (by omega) _
        · exact le_cases s ih hcall hve hnone rest (by omega) _ v

set_option hygiene false in
/-- One step of the monotonicity proof of `eval`: the subexpressions are smaller than `s`. -/
macro "mono_auto" : tactic => `(tactic| repeat' (first
  | exact Le.refl _
  | exact Or.inl rfl
  | le_step (ih _ (by omega) _)
  | le_step (le_bool (ih _ (by omega) _))
  | le_step (le_int (ih _ (by omega) _))
  | le_step (le_set (ih _ (by omega) _))
  | le_step (le_bag (ih _ (by omega) _))
  | le_step (le_rm (ih _ (by omega) _))
  | le_step (le_string (ih _ (by omega) _))
  | le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
  | le_step (le_bag_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_map_entries hO hve _ fun k c hm => by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ExprPair.ExprPair.sizeOf_spec] at h1
      exact ⟨ih k (by omega) _, ih c (by omega) _⟩)
  | le_step (le_array (ih _ (by omega) _))
  | le_step (le_index (ih _ (by omega) _))
  | le_step (le_entries fun i e hm => ih e (by
      have h1 := List.sizeOf_lt_of_mem hm; rw [ArrayEntry.ArrayEntry.sizeOf_spec] at h1; omega) _)
  | le_step (le_cases _ ih hcall hve (Le.refl _) _ (by omega) _ _)
  | exact le_cases _ ih hcall hve (Le.refl _) _ (by omega) _ _
  | (rw [show Program.Program P.1 P.2 P.3 P.4 P.5 = P from rfl])
  | le_step (hpred (by omega) _ _)
  | le_step (hve _ _)
  | le_step (le_set_insert hO hve)
  | le_step (le_set_insert_all hO hve)
  | le_step (le_set_contains' hO hve)
  | le_step (le_subset' hO hve)
  | le_step (le_set_filter hO hve)
  | le_step (le_bag_get' hO hve)
  | le_step (le_bag_set hO hve)
  | le_step (le_bag_merge hO hve)
  | le_step (le_bag_add_all hO hve)
  | le_step (le_sub_bag' hO hve)
  | le_step (le_map_get' hO hve)
  | le_step (le_map_put hO hve)
  | le_step (le_map_without hO hve)
  | le_step (le_map_take hO hve)
  | exact le_map_get' hO hve
  | le_step (hcall _ _ _ _)
  | le_step (happ _ _)
  | exact ih _ (by omega) _
  | (subst_vars; exact ih _ (by omega) _)
  | exact hpred (by omega) _ _
  | exact hcall _ _ _ _
  | exact happ _ _
  | exact le_and fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | exact le_or fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _
  | rw [construct, construct]
  | (split <;> rename_i hc <;> first
      | (rw [hc]; dsimp only) | (rw [hc]) | (rw [dif_pos hc]) | (rw [dif_neg hc])
      | (rw [if_pos hc]) | (rw [if_neg hc]) | skip)
  | (exfalso; omega)))

set_option maxHeartbeats 1000000 in
/-- Monotonicity of `eval` at fuels `n ≤ m`, given it at `n - 1` and `m - 1`. -/
theorem eval_step (hO : O.SoundRest) (hnm : n ≤ m)
    (hpred' : 0 < n → ∀ g' e env, Le (eval O P g' (n - 1) env e) (eval O P g' (m - 1) env e)) :
    ∀ e env, Le (eval O P g n env e) (eval O P g m env e) := by
  have hpred := fun h => hpred' h g
  have hcall := le_call_of hnm hpred
  have happ := le_apply_of hnm hpred
  have hve := le_value_eq' hO (le_call_of (g := false) hnm fun h => hpred' h false)
  suffices h : ∀ s, ∀ e : Expr, sizeOf e < s → ∀ env, Le (eval O P g n env e) (eval O P g m env e) from
    fun e => h _ e (Nat.lt_succ_self _)
  intro s
  induction s with
  | zero => intro e hs; omega
  | succ s ih =>
    intro e hs env
    cases e
    case Choose res tps args tpe pred =>
      simp at hs
      rw [eval, eval]
      le_step (le_list fun a ha => ih a (by have := List.sizeOf_lt_of_mem ha; omega) _)
      by_cases h0 : n ≤ 0
      · rw [dite_eq_left_of_eq_true (eq_true h0)]; exact Or.inl rfl
      rw [dite_eq_right_of_eq_false (eq_false h0),
        dite_eq_right_of_eq_false (eq_false (by omega : ¬ m ≤ 0))]
      obtain ⟨fs, cs, ss, is, eq, ft⟩ := P
      dsimp only
      split
      · rename_i i hi
        obtain ⟨g0, us, params, _, _, body⟩ := i
        dsimp only
        split
        · le_step (hpred (by omega) _ _)
          le_step (le_bool (ih _ (by omega) _))
          exact Le.refl _
        · exact Le.refl _
        · exact Le.refl _
      · exact Le.refl _
      · exact Le.refl _
    all_goals (try simp at hs) <;> rw [eval, eval] <;> mono_auto

theorem eval_mono_all_k (hO : O.SoundRest) :
    ∀ k : Nat, ∀ n m : Int, n.toNat ≤ k → n ≤ m → ∀ g e env,
      Le (eval O P g n env e) (eval O P g m env e)
  | 0 => fun _ _ hn hnm _ => eval_step hO hnm (fun h => absurd h (by omega))
  | k + 1 => fun _ _ hn hnm _ =>
    eval_step hO hnm (fun _ => eval_mono_all_k hO k _ _ (by omega) (by omega))

/-- Fuel monotonicity of `eval`: with more fuel, the result is the same unless it was
`OutOfFuel`. -/
theorem eval_mono_all (hO : O.SoundRest) (hnm : n ≤ m) (e : Expr) (env : Env) :
    Le (eval O P g n env e) (eval O P g m env e) :=
  eval_mono_all_k hO _ n m (Nat.le_refl _) hnm g e env

theorem pred_mono_all (hO : O.SoundRest) (hnm : n ≤ m) :
    0 < n → ∀ e env, Le (eval O P g (n - 1) env e) (eval O P g (m - 1) env e) :=
  fun _ => eval_mono_all hO (by omega)

theorem call_mono_all (hO : O.SoundRest) (hnm : n ≤ m) (f tps tenv vs) :
    Le (call O P g n f tps tenv vs) (call O P g m f tps tenv vs) :=
  le_call_of hnm (pred_mono_all hO hnm) f tps tenv vs

theorem value_eq_mono_all (hO : O.SoundRest) (hnm : n ≤ m) (a b : Value) :
    Le (O.value_eq P n a b) (O.value_eq P m a b) :=
  le_value_eq' hO (call_mono_all (g := false) hO hnm) a b

theorem apply_mono_all (hO : O.SoundRest) (hnm : n ≤ m) (f : Value) (vs : List Value) :
    Le (apply O P g n f vs) (apply O P g m f vs) :=
  le_apply_of hnm (pred_mono_all hO hnm) f vs

/-- A closure applied to values has at most one result, whatever the fuel. -/
theorem apply_ok_unique (hO : O.SoundRest) {f : Value} {vs : List Value} {v v' : Value}
    (h : apply O P g n f vs = .Ok v) (h' : apply O P g m f vs = .Ok v') : v = v' := by
  rcases Int.le_total n m with hnm | hnm
  · have := (apply_mono_all hO hnm f vs).ok h; rw [h'] at this; cases this; rfl
  · have := (apply_mono_all hO hnm f vs).ok h'; rw [h] at this; cases this; rfl

end

end Stainless.Typing
