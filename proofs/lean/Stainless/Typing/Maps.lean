/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Sets

/-!
# Maps in the judgment

The type checker's rules for maps: the application of a map to a key (`Typed.mapApply`), the
update of a key (`Typed.mapUpdated`), and the merge of two maps on a set of keys
(`Typed.mapMerge`). The values of `Map[K, V]` are lists of entries of distinct keys of `K` and
values of `V`, with a default value of `V`. As for sets, the rules ask of the key type that the
oracle's equality decide Lean's equality on its values (`EqDecided`).
-/

namespace Stainless.Typing
open Stainless.Semantics Classical

section
variable {O : Oracle} {P : Program}

theorem mapHasType_iff (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {t u : Ty} :
    ∀ {xs : List MapEntry},
    O.DetA (.map_has_type P env xs t u) true ↔
      ∀ k v, MapEntry.MapEntry k v ∈ xs → HasType O P env k t ∧ HasType O P env v u
  | [] => ⟨fun _ _ _ h => (by cases h), fun _ => Oracle.DetA.leaf fun _ _ => rfl⟩
  | .MapEntry k v :: xs => by
    constructor
    · intro h
      have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
        (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
      simp only [Oracle.rhsWith, Bool.and_eq_true, Oracle.fillA_true] at this
      intro a b hab
      rcases List.mem_cons.mp hab with heq | hab
      · cases heq; exact this.1
      · exact (mapHasType_iff hO hV).mp this.2 a b hab
    · intro h
      refine Oracle.DetA.step hO hV fun qa hqa => ?_
      have h0 := h k v List.mem_cons_self
      simp only [Oracle.rhsWith]
      rw [hqa _ _ h0.1, hqa _ _ h0.2,
        hqa _ _ ((mapHasType_iff hO hV).mpr fun a b hab => h a b (List.mem_cons_of_mem _ hab))]
      rfl

theorem mem_map_keys {k : Value} : ∀ {xs : List MapEntry},
    k ∈ map_keys xs ↔ ∃ v, MapEntry.MapEntry k v ∈ xs
  | [] => by simp [map_keys]
  | .MapEntry x w :: xs => by
    simp only [map_keys, List.mem_cons, mem_map_keys]
    constructor
    · rintro (rfl | ⟨v, hv⟩)
      · exact ⟨w, .inl rfl⟩
      · exact ⟨v, .inr hv⟩
    · rintro ⟨v, h | h⟩
      · cases h; exact .inl rfl
      · exact .inr ⟨v, h⟩

theorem hasType_map (hO : O.Sound) (hV : Equivalent.RespectsValues O) {env : Env} {v : Value}
    {t u : Ty} :
    HasType O P env v (.MapType t u) ↔
      ∃ kt vt xs d, v = .MapV kt vt xs d ∧ erase kt = erase (O.resolve (env_types env) t) ∧
        erase vt = erase (O.resolve (env_types env) u) ∧ HasType O P env d u ∧
        (∀ k w, MapEntry.MapEntry k w ∈ xs → HasType O P env k t ∧ HasType O P env w u) ∧
        ∃ n, distinct_values O P n (map_keys xs) = .Ok true := by
  constructor
  · intro h
    have := h.rhs (Oracle.consistent_fillA hO hV fun _ => false)
      (Oracle.respecting_fillA hO hV fun _ _ _ => rfl)
    simp only [Oracle.rhsWith] at this
    cases v <;> try (simp at this; done)
    rename_i kt vt xs d
    simp only [Bool.and_eq_true, Oracle.fillA_true, decide_eq_true_eq] at this
    exact ⟨kt, vt, xs, d, rfl, this.1.1, this.1.2, this.2.1,
      (mapHasType_iff hO hV).mp this.2.2.1, this.2.2.2⟩
  · rintro ⟨kt, vt, xs, d, rfl, hk, hv, hd, hxs, hn⟩
    refine Oracle.DetA.step hO hV fun qa hqa => ?_
    simp only [Oracle.rhsWith]
    rw [hqa _ _ hd, hqa _ _ ((mapHasType_iff hO hV).mpr hxs)]
    simpa [hk, hv] using hn

/-- The entries of a map: keys of `t` and values of `u`, and distinct keys. -/
def MapGood (O : Oracle) (P : Program) (env : Env) (t u : Ty) (xs : List MapEntry) : Prop :=
  (∀ k w, MapEntry.MapEntry k w ∈ xs → HasType O P env k t ∧ HasType O P env w u) ∧
    (map_keys xs).Nodup

theorem map_get_ok (hO : O.Sound) {m : Int} {k d : Value} : ∀ {xs : List MapEntry},
    (∀ x ∈ map_keys xs, O.value_eq P m x k = .Ok (decide (x = k))) →
    ∃ a, O.map_get P m xs k d = .Ok a
  | [], _ => ⟨d, by rw [hO.map_get]⟩
  | .MapEntry x w :: rest, h => by
    rw [hO.map_get]
    dsimp only
    rw [h x (by simp [map_keys])]
    dsimp only
    by_cases hx : x = k
    · subst hx; exact ⟨w, by simp⟩
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceDIte]
      exact map_get_ok hO fun y hy => h y (by simp [map_keys, hy])

theorem map_remove_eq (hO : O.Sound) {m : Int} {k : Value} : ∀ {xs : List MapEntry},
    (∀ x ∈ map_keys xs, O.value_eq P m x k = .Ok (decide (x = k))) →
    ∃ ys, map_remove O.lowA P m xs k = .Ok ys ∧ (∀ e ∈ ys, e ∈ xs) ∧
      ((map_keys xs).Nodup → (map_keys ys).Nodup ∧ k ∉ map_keys ys)
  | [], _ => ⟨[], by simp [map_remove], by simp, fun _ => by simp [map_keys]⟩
  | .MapEntry x w :: rest, h => by
    rw [map_remove, Oracle.lowA_value_eq]
    rw [h x (by simp [map_keys])]
    dsimp only
    by_cases hx : x = k
    · subst hx
      simp only [decide_true, ↓reduceDIte]
      obtain ⟨ys, hys, hsub, hnd⟩ := map_remove_eq hO (xs := rest) fun y hy =>
        h y (by simp [map_keys, hy])
      refine ⟨ys, hys, fun e he => List.mem_cons_of_mem _ (hsub e he), fun hn => ?_⟩
      simp only [map_keys, List.nodup_cons] at hn
      exact hnd hn.2
    · simp only [hx, decide_false, Bool.false_eq_true, ↓reduceDIte]
      obtain ⟨ys, hys, hsub, hnd⟩ := map_remove_eq hO (xs := rest) fun y hy =>
        h y (by simp [map_keys, hy])
      rw [hys]
      refine ⟨.MapEntry x w :: ys, rfl, fun e he => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub e he)
      · simp only [map_keys, List.nodup_cons] at hn
        obtain ⟨h1, h2⟩ := hnd hn.2
        refine ⟨?_, ?_⟩
        · simp only [map_keys, List.nodup_cons]
          refine ⟨fun hx' => hn.1 ?_, h1⟩
          obtain ⟨v, hv⟩ := mem_map_keys.mp hx'
          exact mem_map_keys.mpr ⟨v, hsub _ hv⟩
        · simp only [map_keys, List.mem_cons, not_or]
          exact ⟨Ne.symm hx, h2⟩

theorem map_put_good (hO : O.Sound) {m : Int} {env : Env} {t u : Ty} {xs : List MapEntry}
    {k v : Value} (hk : ∀ x ∈ map_keys xs, O.value_eq P m x k = .Ok (decide (x = k)))
    (hg : MapGood O P env t u xs) (hkt : HasType O P env k t) (hvu : HasType O P env v u) :
    ∃ ys, map_put O.lowA P m xs k v = .Ok ys ∧ MapGood O P env t u ys ∧
      ∀ x ∈ map_keys ys, x = k ∨ x ∈ map_keys xs := by
  obtain ⟨zs, hzs, hsub, hnd⟩ := map_remove_eq hO hk
  obtain ⟨h1, h2⟩ := hnd hg.2
  refine ⟨.MapEntry k v :: zs, by rw [map_put, hzs], ⟨fun a b hab => ?_, ?_⟩, fun x hx => ?_⟩
  · rcases List.mem_cons.mp hab with heq | hab
    · cases heq; exact ⟨hkt, hvu⟩
    · exact hg.1 a b (hsub _ hab)
  · simp only [map_keys, List.nodup_cons]; exact ⟨h2, h1⟩
  · simp only [map_keys, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact .inl rfl
    · obtain ⟨w, hw⟩ := mem_map_keys.mp hx
      exact .inr (mem_map_keys.mpr ⟨w, hsub _ hw⟩)

theorem map_without_eq (hO : O.Sound) {m : Int} {ks : List Value} : ∀ {xs : List MapEntry},
    (∀ x ∈ map_keys xs, ∀ y ∈ ks, O.value_eq P m y x = .Ok (decide (y = x))) →
    ∃ ys, map_without O.lowA P m xs ks = .Ok ys ∧ (∀ e ∈ ys, e ∈ xs) ∧
      ((map_keys xs).Nodup → (map_keys ys).Nodup)
  | [], _ => ⟨[], by simp [map_without], by simp, fun _ => by simp [map_keys]⟩
  | .MapEntry k w :: rest, h => by
    rw [map_without, Oracle.lowA_set_contains]
    rw [set_contains_eq hO (h k (by simp [map_keys]))]
    dsimp only
    obtain ⟨ys, hys, hsub, hnd⟩ := map_without_eq hO (xs := rest) fun x hx =>
      h x (by simp [map_keys, hx])
    rw [hys]
    dsimp only
    by_cases hk : k ∈ ks
    · simp only [hk, decide_true, ↓reduceDIte]
      refine ⟨ys, rfl, fun e he => List.mem_cons_of_mem _ (hsub e he), fun hn => ?_⟩
      simp only [map_keys, List.nodup_cons] at hn
      exact hnd hn.2
    · simp only [hk, decide_false, Bool.false_eq_true, ↓reduceDIte]
      refine ⟨.MapEntry k w :: ys, rfl, fun e he => ?_, fun hn => ?_⟩
      · rcases List.mem_cons.mp he with rfl | he
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hsub e he)
      · simp only [map_keys, List.nodup_cons] at hn ⊢
        refine ⟨fun hx' => hn.1 ?_, hnd hn.2⟩
        obtain ⟨v, hv⟩ := mem_map_keys.mp hx'
        exact mem_map_keys.mpr ⟨v, hsub _ hv⟩

theorem map_take_good (hO : O.Sound) {m : Int} {env : Env} {t u : Ty} {xs : List MapEntry}
    {d : Value} (L : List Value) (hE : EqAt O P m L) (hxs : ∀ x ∈ map_keys xs, x ∈ L)
    (hxg : ∀ k w, MapEntry.MapEntry k w ∈ xs → HasType O P env w u)
    (hd : HasType O P env d u) :
    ∀ {ks : List Value} {acc : List MapEntry}, (∀ k ∈ ks, k ∈ L ∧ HasType O P env k t) →
      (∀ x ∈ map_keys acc, x ∈ L) → MapGood O P env t u acc →
      ∃ zs, map_take O.lowA P m acc ks xs d = .Ok zs ∧ MapGood O P env t u zs ∧
        ∀ x ∈ map_keys zs, x ∈ L
  | [], acc, _, hacc, hg => ⟨acc, by rw [map_take], hg, hacc⟩
  | k :: rest, acc, hks, hacc, hg => by
    rw [map_take]
    obtain ⟨hkL, hkt⟩ := hks k List.mem_cons_self
    obtain ⟨a, ha⟩ := map_get_ok hO (d := d) (xs := xs) fun x hx => hE x (hxs x hx) k hkL
    rw [Oracle.lowA_map_get, ha]
    dsimp only
    have hau : HasType O P env a u := by
      rcases map_get_val hO.toSoundRest ha with rfl | ⟨x, hx⟩
      · exact hd
      · exact hxg x a hx
    obtain ⟨ys, hys, hyg, hyk⟩ :=
      map_put_good hO (fun x hx => hE x (hacc x hx) k hkL) hg hkt hau
    rw [hys]
    dsimp only
    refine map_take_good hO L hE hxs hxg hd (fun k' hk' => hks k' (List.mem_cons_of_mem _ hk'))
      (fun x hx => ?_) hyg
    rcases hyk x hx with rfl | h
    · exact hkL
    · exact hacc x h

theorem strict_mapApply : BinStrict O P .MapApply (fun fuel mv k => match mv with
    | .MapV _ _ xs d => O.map_get P fuel xs k d | _ => .Stuck) := by
  intro _ _ _ _ v w ha hb
  rw [eval]; simp only [ha, hb]
  cases v <;> rfl

theorem strict_mapUpdated : TernStrict O P .MapUpdated (fun fuel mv k v => match mv with
    | .MapV kt vt xs d => (match map_put O.lowA P fuel xs k v with
      | .Ok ys => .Ok (.MapV kt vt ys d) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ _ u v w ha hb hc
  rw [eval]; simp only [ha, hb, hc]
  cases u <;> rfl

theorem strict_mapMerge : TernStrict O P .MapMerge (fun fuel s m1 m2 => match s, m1, m2 with
    | .SetV _ ks, .MapV _ _ xs d1, .MapV kt vt ys d2 => (match map_without O.lowA P fuel ys ks with
      | .Ok rest => (match map_take O.lowA P fuel rest ks xs d1 with
        | .Ok zs => .Ok (.MapV kt vt zs d2) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _, _, _ => .Stuck) := by
  intro _ _ _ _ _ u v w ha hb hc
  rw [eval]; simp only [eval_set, ha, hb, hc]
  cases u <;> (try rfl) <;> cases v <;> (try rfl) <;> cases w <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- An operation of three operands, which `g` computes from the operands' values with every
fuel from some fuel on. -/
theorem Typed.ternFuel (hO : O.Sound) {mk : Expr → Expr → Expr → Expr}
    {g : Int → Value → Value → Value → Result Value} (hs : TernStrict O P mk g)
    {a b c : Expr} {A B D T : Ty} (ha : Typed O P S C Φ Γ a A) (hb : Typed O P S C Φ Γ b B)
    (hc : Typed O P S C Φ Γ c D)
    (hg : ∀ env, Sat O P Γ env → Φ env → ∀ u v w, Evals O P env a u → Evals O P env b v →
      Evals O P env c w → HasType O P env u A → HasType O P env v B → HasType O P env w D →
      ∃ N, ∀ m, N ≤ m → ∃ r, g m u v w = .Ok r ∧ HasType O P env r T) :
    Typed O P S C Φ Γ (mk a b c) T :=
  .op (args := [a, b, c]) (As := [A, B, D]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ha
    · exact hb
    · exact hc) fun env hs' hφ vs hvs hts => by
    obtain ⟨u, vs1, rfl, hu, hvs1⟩ := evalsList_cons_inv hvs
    obtain ⟨v, vs2, rfl, hv, hvs2⟩ := evalsList_cons_inv hvs1
    obtain ⟨w, vs3, rfl, hw, -⟩ := evalsList_cons_inv hvs2
    cases hts with
    | cons hA hts =>
      cases hts with
      | cons hB hts =>
        cases hts with
        | cons hD _ =>
          obtain ⟨N, hN⟩ := hg env hs' hφ u v w hu hv hw hA hB hD
          obtain ⟨n1, h1⟩ := hu
          obtain ⟨n2, h2⟩ := hv
          obtain ⟨n3, h3⟩ := hw
          obtain ⟨r, hr, hT⟩ := hN (Max.max (Max.max n1 n2) (Max.max n3 N)) (by omega)
          refine ⟨r, ⟨Max.max (Max.max n1 n2) (Max.max n3 N), ?_⟩, hT⟩
          rw [hs _ _ _ _ _ _ _ _ (eval_mono hO (by omega) h1) (eval_mono hO (by omega) h2)
            (eval_mono hO (by omega) h3)]
          exact hr

/-- The application of a map to a key: the value of its entry, or the default. -/
theorem Typed.mapApply (hO : O.Sound) (hV : Equivalent.RespectsValues O) {mp k : Expr} {t u : Ty}
    (hm : Typed O P S C Φ Γ mp (.MapType t u)) (hk : Typed O P S C Φ Γ k t)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.MapApply mp k) u :=
  .binFuel hO strict_mapApply hm hk fun env hs' hφ v w _ _ hv hw => by
    obtain ⟨kt, vt, xs, d, rfl, -, -, hd, hxs, -⟩ := (hasType_map hO hV).mp hv
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (L := w :: map_keys xs) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hw
      · obtain ⟨y, hy⟩ := mem_map_keys.mp hx
        exact (hxs _ _ hy).1
    refine ⟨N, fun m hm => ?_⟩
    obtain ⟨a, ha⟩ := map_get_ok hO (d := d) (xs := xs) fun x hx =>
      hN m hm x (List.mem_cons_of_mem _ hx) w List.mem_cons_self
    refine ⟨a, ha, ?_⟩
    rcases map_get_val hO.toSoundRest ha with rfl | ⟨x, hx⟩
    · exact hd
    · exact (hxs x a hx).2

/-- The update of a key of a map. -/
theorem Typed.mapUpdated (hO : O.Sound) (hV : Equivalent.RespectsValues O) {mp k e : Expr}
    {t u : Ty}
    (hm : Typed O P S C Φ Γ mp (.MapType t u)) (hk : Typed O P S C Φ Γ k t)
    (he : Typed O P S C Φ Γ e u)
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.MapUpdated mp k e) (.MapType t u) :=
  .ternFuel hO strict_mapUpdated hm hk he fun env hs' hφ mv kv v _ _ _ hmv hkt hvu => by
    obtain ⟨kt, vt, xs, d, rfl, hk, hvt, hd, hxs, n1, hdist⟩ := (hasType_map hO hV).mp hmv
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ) (L := kv :: map_keys xs) fun x hx => by
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hkt
      · obtain ⟨y, hy⟩ := mem_map_keys.mp hx
        exact (hxs _ _ hy).1
    refine ⟨Max.max N n1, fun m hm => ?_⟩
    have hEm := hN m (by omega)
    have hnd := nodup_of_distinct hO (fun u hu => hcL u (List.mem_cons_of_mem _ hu))
      (hEm.sub fun _ h => List.mem_cons_of_mem _ h) (by omega)
      hdist
    obtain ⟨ys, hys, hyg, hyk⟩ := map_put_good hO
      (fun x hx => hEm x (List.mem_cons_of_mem _ hx) kv List.mem_cons_self) ⟨hxs, hnd⟩ hkt hvu
    dsimp only
    rw [hys]
    have hsubY : ∀ x ∈ map_keys ys, x ∈ kv :: map_keys xs := fun x hx => by
      rcases hyk x hx with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ h
    refine ⟨_, rfl, (hasType_map hO hV).mpr ⟨kt, vt, ys, d, rfl, hk, hvt, hd, hyg.1,
      distinct_of_nodup hO (fun u hu => hcL u (hsubY u hu)) (hEm.sub hsubY) hyg.2⟩⟩

/-- The merge of two maps on a set of keys: the values of the first map for the keys of the set,
and the entries of the second for the other keys, with the second's default. -/
theorem Typed.mapMerge (hO : O.Sound) (hV : Equivalent.RespectsValues O) {s m1 m2 : Expr} {t u : Ty}
    (hs : Typed O P S C Φ Γ s (.SetType t)) (h1 : Typed O P S C Φ Γ m1 (.MapType t u))
    (h2 : Typed O P S C Φ Γ m2 (.MapType t u))
    (hE : ∀ env, Sat O P Γ env → Φ env → EqDecided O P env t) :
    Typed O P S C Φ Γ (.MapMerge s m1 m2) (.MapType t u) :=
  .ternFuel hO strict_mapMerge hs h1 h2 fun env hs' hφ sv v1 v2 _ _ _ hsv hv1 hv2 => by
    obtain ⟨b, ks, rfl, -, hks, -⟩ := (hasType_set hO hV).mp hsv
    obtain ⟨_, _, xs, d1, rfl, -, -, hd1, hxs, -⟩ := (hasType_map hO hV).mp hv1
    obtain ⟨kt, vt, ys, d2, rfl, hk, hvt, hd2, hys, n2, hdist⟩ := (hasType_map hO hV).mp hv2
    have hkey : ∀ {zs : List MapEntry},
        (∀ k w, MapEntry.MapEntry k w ∈ zs → HasType O P env k t ∧ HasType O P env w u) →
        ∀ x ∈ map_keys zs, HasType O P env x t := fun hz x hx => by
      obtain ⟨y, hy⟩ := mem_map_keys.mp hx
      exact (hz _ _ hy).1
    obtain ⟨hcL, N, hN⟩ := eqAt_eventually hO (hE env hs' hφ)
      (L := ks ++ map_keys xs ++ map_keys ys) fun x hx => by
        simp only [List.mem_append] at hx
        rcases hx with (hx | hx) | hx
        · exact hks x hx
        · exact hkey hxs x hx
        · exact hkey hys x hx
    refine ⟨Max.max N n2, fun m hm => ?_⟩
    have hEm := hN m (by omega)
    have hsubY : ∀ x ∈ map_keys ys, x ∈ ks ++ map_keys xs ++ map_keys ys := fun _ h => by simp [h]
    have hnd := nodup_of_distinct hO (fun u hu => hcL u (hsubY u hu)) (hEm.sub hsubY) (by omega)
      hdist
    obtain ⟨rest, hrest, hrsub, hrnd⟩ := map_without_eq hO (ks := ks) (xs := ys)
      fun x hx y hy => hEm y (by simp [hy]) x (by simp [hx])
    have hrk : ∀ x ∈ map_keys rest, x ∈ ks ++ map_keys xs ++ map_keys ys := fun x hx => by
      obtain ⟨w, hw⟩ := mem_map_keys.mp hx
      simp [mem_map_keys.mpr ⟨w, hrsub _ hw⟩]
    obtain ⟨zs, hzs, hzg, hzk⟩ := map_take_good hO (env := env) (t := t) (u := u)
      (xs := xs) (d := d1) _ hEm (fun x hx => by simp [hx]) (fun k w h => (hxs k w h).2) hd1
      (ks := ks) (acc := rest) (fun k hk => ⟨by simp [hk], hks k hk⟩) hrk
      ⟨fun k w h => hys k w (hrsub _ h), hrnd hnd⟩
    dsimp only
    rw [hrest]
    dsimp only
    rw [hzs]
    exact ⟨_, rfl, (hasType_map hO hV).mpr ⟨kt, vt, zs, d2, rfl, hk, hvt, hd2, hzg.1,
      distinct_of_nodup hO (fun u hu => hcL u (hzk u hu)) (hEm.sub hzk) hzg.2⟩⟩

end

end Stainless.Typing
