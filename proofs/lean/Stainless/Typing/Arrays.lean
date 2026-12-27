/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Subtyping

/-!
# Arrays in the judgment

The type checker's rules for arrays: a finite array of elements of a type, whose length is in
the range of the arrays (`Typed.finiteArray`), the selection of an element at an index in the
array's bounds (`Typed.arraySelect`, where the bounds are the checker's verification
condition), the update of an element (`Typed.arrayUpdated`), the length of an array
(`Typed.arrayLength`), and a large array of a size, a default element and elements at some
indices (`Typed.largeArray`, where the size being nonnegative is the verification condition). The values of `Array[T]` are the lists of values of `T` of fewer than
2^31 elements, and indices are 32-bit signed bit-vectors.
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable {O : Oracle} {P : Program}

theorem allHaveType_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {t : Ty} :
    ∀ {vs : List Value}, O.DetA (.all_have_type P env vs t) true ↔ ∀ v ∈ vs, HasType O P env v t
  | [] => ⟨fun _ v h => (by cases h), fun _ => Oracle.DetA.leaf fun _ _ => rfl⟩
  | v :: vs => by
    constructor
    · intro h
      have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
        (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
      simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true] at this
      intro u hu
      rcases List.mem_cons.mp hu with rfl | hu
      · exact this.1
      · exact (allHaveType_iff hO hV).mp this.2 u hu
    · intro h
      refine Oracle.DetA.step hO hV fun qa hqa => ?_
      simp only [Oracle.rhsWith]
      rw [hqa _ _ (h v List.mem_cons_self),
        hqa _ _ ((allHaveType_iff hO hV).mpr fun u hu => h u (List.mem_cons_of_mem _ hu))]
      rfl

theorem values_length_eq : ∀ vs : List Value, values_length vs = vs.length
  | [] => by simp [values_length]
  | _ :: vs => by simp [values_length, values_length_eq vs]; omega

theorem hasType_array (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {t : Ty} :
    HasType O P env v (.ArrayType t) ↔
      ∃ vs, v = .ArrayV vs ∧ (∀ u ∈ vs, HasType O P env u t) ∧ (vs.length : Int) < pow2 31 := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try (simp at this; done)
    rename_i vs
    simp only [Bool.and_eq_true, Oracle.fillA_true, decide_eq_true_eq] at this
    exact ⟨vs, rfl, (allHaveType_iff hO hV).mp this.1, values_length_eq vs ▸ this.2⟩
  · rintro ⟨vs, rfl, hall, hl⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ ((allHaveType_iff hO hV).mpr hall)]
    simpa [values_length_eq] using hl

theorem array_get_mem : ∀ {vs : List Value} {i : Int} {v : Value},
    array_get vs i = .Ok v → v ∈ vs
  | [], _, _, h => by simp [array_get] at h
  | w :: vs, i, v, h => by
    simp only [array_get] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (array_get_mem h)

theorem array_get_ok : ∀ {vs : List Value} {i : Int}, 0 ≤ i → i < vs.length →
    ∃ v, array_get vs i = .Ok v
  | [], _, _, h => by simp at h; omega
  | w :: vs, i, h0, h1 => by
    simp only [array_get]
    split
    · exact ⟨w, rfl⟩
    · exact array_get_ok (by omega) (by simp at h1; omega)

theorem array_set_ok {v : Value} : ∀ {vs : List Value} {i : Int}, 0 ≤ i → i < vs.length →
    ∃ ws, array_set vs i v = .Ok ws ∧ ws.length = vs.length ∧ ∀ u ∈ ws, u ∈ vs ∨ u = v
  | [], _, _, h => by simp at h; omega
  | w :: vs, i, h0, h1 => by
    simp only [array_set]
    split
    · refine ⟨v :: vs, rfl, rfl, fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inr rfl
      · exact .inl (List.mem_cons_of_mem _ hu)
    · obtain ⟨ws, hws, hl, hm⟩ := array_set_ok (v := v) (vs := vs) (i := i - 1) (by omega)
        (by simp at h1; omega)
      rw [hws]
      refine ⟨w :: ws, rfl, by simp [hl], fun u hu => ?_⟩
      rcases List.mem_cons.mp hu with rfl | hu
      · exact .inl List.mem_cons_self
      · rcases hm u hu with h | h
        · exact .inl (List.mem_cons_of_mem _ h)
        · exact .inr h

theorem argsHaveTypes_replicate {env : Env} {t : Ty} : ∀ {vs : List Value} {n : Nat},
    ArgsHaveTypes O P env vs (List.replicate n t) → ∀ v ∈ vs, HasType O P env v t
  | [], _, _, _, h => by cases h
  | _ :: _, 0, h, _, _ => by cases h
  | _ :: _, n + 1, h, v, hv => by
    cases h with
    | cons h1 h2 =>
      rcases List.mem_cons.mp hv with rfl | hv
      · exact h1
      · exact argsHaveTypes_replicate h2 v hv

theorem eval_list_cons_ok {m : Int} {env : Env} {e : Expr} {es : List Expr} {vs : List Value}
    (h : eval_list O.lowA P true m env (e :: es) = .Ok vs) :
    ∃ v vs', vs = v :: vs' ∧ eval O.lowA P true m env e = .Ok v ∧ eval_list O.lowA P true m env es = .Ok vs' := by
  rw [eval_list] at h
  split at h
  · split at h
    · cases h; exact ⟨_, _, rfl, by assumption, by assumption⟩
    all_goals cases h
  all_goals cases h

/-- The expression of an entry of a large array. -/
def entryExpr : ArrayEntry → Expr
  | .ArrayEntry _ e => e

theorem eval_entries_ok {m : Int} {env : Env} : ∀ {es : List ArrayEntry} {vs : List Value},
    eval_list O.lowA P true m env (es.map entryExpr) = .Ok vs →
    ∃ evs, eval_entries O.lowA P true m env es = .Ok evs ∧
      ∀ j v, ArrayEntryValue.ArrayEntryValue j v ∈ evs → v ∈ vs
  | [], vs, h => by
    rw [List.map_nil, eval_list] at h
    cases h
    exact ⟨[], by rw [eval_entries], fun _ _ h => by cases h⟩
  | .ArrayEntry i e :: es, vs, h => by
    obtain ⟨v, vs', rfl, h1, h2⟩ := eval_list_cons_ok (e := e) (es := es.map entryExpr) h
    obtain ⟨evs, he, hm⟩ := eval_entries_ok h2
    refine ⟨_, by rw [eval_entries, h1, he], fun j w hw => ?_⟩
    rcases List.mem_cons.mp hw with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (hm j w h)

theorem entry_at_mem (d : Value) : ∀ (es : List ArrayEntryValue) (i : Int),
    entry_at es i d = d ∨ ∃ j, ArrayEntryValue.ArrayEntryValue j (entry_at es i d) ∈ es
  | [], _ => Or.inl (by simp only [entry_at])
  | .ArrayEntryValue j v :: es, i => by
    simp only [entry_at]
    by_cases h : i = j
    · rw [dif_pos h]; exact Or.inr ⟨j, List.mem_cons_self⟩
    · rw [dif_neg h]
      rcases entry_at_mem d es i with h' | ⟨k, hk⟩
      · exact Or.inl h'
      · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk⟩

theorem array_fill_spec (d : Value) (es : List ArrayEntryValue) : ∀ (k : Nat) (i n : Int),
    (n - i).toNat = k → (array_fill i n d es).length = k ∧
      ∀ v ∈ array_fill i n d es, ∃ j, v = entry_at es j d
  | 0, i, n, hk => by
    rw [array_fill, dif_pos (by omega)]
    exact ⟨rfl, fun _ h => by cases h⟩
  | k + 1, i, n, hk => by
    rw [array_fill, dif_neg (by omega)]
    obtain ⟨hl, hm⟩ := array_fill_spec d es k (i + 1) n (by omega)
    refine ⟨by rw [List.length_cons, hl], fun v hv => ?_⟩
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨i, rfl⟩
    · exact hm v hv

theorem bv_int_lt {x : Int} (h : x < pow2 32) : bv_int true 32 x < pow2 31 := by
  have : pow2 32 = 2 * pow2 31 := pow2_succ (by omega)
  simp only [bv_int, twos, ↓reduceDIte]
  rw [show (32 : Int) - 1 = 31 from rfl]
  split <;> omega

theorem strict_arraySelect : BinStrict O P .ArraySelect (fun _ a i => match a, i with
    | .ArrayV vs, .BVV s w x => array_get vs (bv_int s w x) | _, _ => .Stuck) := by
  intro _ _ _ _ v w ha hb
  rw [eval]; simp only [eval_array, eval_index, ha, hb]
  cases v <;> cases w <;> rfl

theorem strict_arrayLength : UnStrict O P .ArrayLength (fun _ a => match a with
    | .ArrayV vs => .Ok (bv true 32 (values_length vs)) | _ => .Stuck) := by
  intro _ _ _ v ha
  rw [eval]; simp only [eval_array, ha]
  cases v <;> rfl

theorem strict_arrayUpdated : TernStrict O P .ArrayUpdated (fun _ a i u => match a, i with
    | .ArrayV vs, .BVV s w x => (match array_set vs (bv_int s w x) u with
      | .Ok ws => .Ok (.ArrayV ws) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _ => .Stuck) := by
  intro _ _ _ _ _ u v w ha hb hc
  rw [eval]; simp only [eval_array, eval_index, ha, hb, hc]
  cases u <;> cases v <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- The selection of an element of an array, at an index in its bounds. -/
theorem Typed.arraySelect (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a i : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.ArrayType t)) (hi : Typed O P S C Φ Γ i (.BVType true 32))
    (hb : ∀ env, Sat O P Γ env → Φ env → ∀ vs x, Evals O P env a (.ArrayV vs) →
      Evals O P env i (.BVV true 32 x) → 0 ≤ bv_int true 32 x ∧ bv_int true 32 x < vs.length) :
    Typed O P S C Φ Γ (.ArraySelect a i) t :=
  .bin hO strict_arraySelect ha hi fun env hs hφ v w hv hw hA hB => by
    obtain ⟨vs, rfl, hall, -⟩ := (hasType_array hO hV).mp hA
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hB
    obtain ⟨h0, h1⟩ := hb env hs hφ vs x hv hw
    obtain ⟨u, hu⟩ := array_get_ok h0 h1
    exact ⟨u, Eventually.pure hu, hall u (array_get_mem hu)⟩

/-- The update of an element of an array, at an index in its bounds. -/
theorem Typed.arrayUpdated (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a i e : Expr}
    {t : Ty}
    (ha : Typed O P S C Φ Γ a (.ArrayType t)) (hi : Typed O P S C Φ Γ i (.BVType true 32))
    (he : Typed O P S C Φ Γ e t)
    (hb : ∀ env, Sat O P Γ env → Φ env → ∀ vs x, Evals O P env a (.ArrayV vs) →
      Evals O P env i (.BVV true 32 x) → 0 ≤ bv_int true 32 x ∧ bv_int true 32 x < vs.length) :
    Typed O P S C Φ Γ (.ArrayUpdated a i e) (.ArrayType t) :=
  .tern hO strict_arrayUpdated ha hi he fun env hs hφ u v w hu hv _ hA hB hT => by
    obtain ⟨vs, rfl, hall, hl⟩ := (hasType_array hO hV).mp hA
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hB
    obtain ⟨h0, h1⟩ := hb env hs hφ vs x hu hv
    obtain ⟨ws, hws, hlen, hm⟩ := array_set_ok (v := w) h0 h1
    refine ⟨.ArrayV ws, Eventually.pure (by simp only [hws]), (hasType_array hO hV).mpr
      ⟨ws, rfl, fun z hz => ?_, by rw [hlen]; exact hl⟩⟩
    rcases hm z hz with h | rfl
    · exact hall z h
    · exact hT

/-- The length of an array, as a 32-bit signed bit-vector. -/
theorem Typed.arrayLength (hO : O.Sound) (hV : Equivalent.RespectsValues O) {a : Expr} {t : Ty}
    (ha : Typed O P S C Φ Γ a (.ArrayType t)) :
    Typed O P S C Φ Γ (.ArrayLength a) (.BVType true 32) :=
  .un hO strict_arrayLength ha fun _ _ _ v _ hA => by
    obtain ⟨vs, rfl, -, -⟩ := (hasType_array hO hV).mp hA
    exact ⟨_, Eventually.pure rfl, hasType_bvV⟩

/-- A large array of a size, of a default element and of elements at some indices. -/
theorem Typed.largeArray (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {elems : List ArrayEntry} {d n : Expr} {t : Ty}
    (he : ∀ e ∈ elems.map entryExpr, Typed O P S C Φ Γ e t) (hd : Typed O P S C Φ Γ d t)
    (hn : Typed O P S C Φ Γ n (.BVType true 32))
    (hsz : ∀ env, Sat O P Γ env → Φ env → ∀ x, Evals O P env n (.BVV true 32 x) →
      0 ≤ bv_int true 32 x) :
    Typed O P S C Φ Γ (.LargeArray elems d n) (.ArrayType t) :=
  .op (args := d :: n :: elems.map entryExpr)
    (As := t :: .BVType true 32 :: List.replicate (elems.map entryExpr).length t) (by simp)
    (fun a A h => by
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | h
      · exact hd
      · exact hn
      · obtain ⟨rfl⟩ := List.eq_of_mem_replicate (List.of_mem_zip h).2
        exact he a (List.of_mem_zip h).1)
    fun env hs hφ vs hvs hts => by
    obtain ⟨N, hN⟩ := hvs
    obtain ⟨dv, vs1, rfl, h1, hN1⟩ := eval_list_cons_ok hN
    obtain ⟨sv, vs2, rfl, h2, hN2⟩ := eval_list_cons_ok hN1
    cases hts with
    | cons hD hts =>
      cases hts with
      | cons hS hts =>
        obtain ⟨x, rfl, -, hx⟩ := hasType_bv.mp hS
        have h0 := hsz env hs hφ x ⟨N, h2⟩
        obtain ⟨evs, hevs, hm⟩ := eval_entries_ok hN2
        obtain ⟨hl, hall⟩ := array_fill_spec dv evs _ 0 (bv_int true 32 x) rfl
        refine ⟨.ArrayV (array_fill 0 (bv_int true 32 x) dv evs), ⟨N, ?_⟩,
          (hasType_array hO hV).mpr ⟨_, rfl, fun v hv => ?_, ?_⟩⟩
        · rw [eval]
          simp only [hevs, h1, eval_index, h2]
          rw [dif_neg (by omega)]
        · obtain ⟨j, rfl⟩ := hall v hv
          rcases entry_at_mem dv evs j with h | ⟨k, hk⟩
          · rw [h]; exact hD
          · exact argsHaveTypes_replicate hts _ (hm k _ hk)
        · rw [hl]; have := bv_int_lt hx; omega

/-- A finite array of elements of a type, of fewer than 2^31 elements. -/
theorem Typed.finiteArray (hO : O.Sound) (hV : Equivalent.RespectsValues O)
    {es : List Expr} {t : Ty}
    (he : ∀ e ∈ es, Typed O P S C Φ Γ e t) (hl : (es.length : Int) < pow2 31) :
    Typed O P S C Φ Γ (.FiniteArray es) (.ArrayType t) :=
  .op (args := es) (As := List.replicate es.length t) (by simp)
    (fun e A h => by
      obtain ⟨rfl⟩ := List.eq_of_mem_replicate (List.of_mem_zip h).2
      exact he e (List.of_mem_zip h).1)
    fun env _ _ vs hvs hts => by
    obtain ⟨n, hn⟩ := hvs
    refine ⟨.ArrayV vs, ⟨n, by rw [eval, hn]⟩, (hasType_array hO hV).mpr
      ⟨vs, rfl, argsHaveTypes_replicate hts, ?_⟩⟩
    rw [hts.length_eq, List.length_replicate]
    exact hl

end

end Stainless.Typing
