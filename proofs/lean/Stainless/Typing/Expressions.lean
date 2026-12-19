/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Literals

/-!
# Equality, maxima, quantifiers and errors in the judgment

The type checker's rules for the equality of values of one type (`Typed.equals`, where the
semantics' comparison decides the values of the type, as it does those of the primitive types:
`Typed.equalsPrim`), for the maximum of integers (`Typed.max`), for quantified propositions
(`Typed.forall_`, which the semantics evaluates to propositions, of `PropType`), and for errors
(`Typed.error`, which the type checker types under a verification condition that they are
unreachable).
-/

namespace Stainless.Typing
open Stainless.Semantics

section
variable {O : Oracle} {P : Program}

theorem strict_equals : BinStrict O P .Equals (fun n v w => boolR (O.value_eq P n v w)) := by
  intro fuel _ _ _ v w ha hb
  rw [eval, ha, hb]; generalize O.value_eq P fuel v w = r; cases r <;> rfl

/-- The comparison of primitive values decides their equality. -/
theorem value_eq_prim (hO : O.Sound) {A : Ty} (hA : Prim A) {env : Env} {v w : Value}
    (hv : HasType O P env v A) (hw : HasType O P env w A) :
    ∃ b, ∀ n, O.value_eq P n v w = .Ok b := by
  rw [hA.hasType_iff] at hv hw
  cases hA <;> cases v <;> simp [prim_has_type] at hv <;> cases w <;>
    simp [prim_has_type] at hw <;> exact ⟨_, fun n => by rw [hO.value_eq]⟩

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}
  {a b : Expr}

/-- The equality of values of one type, where the comparison of the values of the type
eventually answers. -/
theorem Typed.equals (hO : O.Sound) {A : Ty} (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A)
    (hd : ∀ env, Sat O P Γ env → Φ env → ∀ v w, HasType O P env v A → HasType O P env w A →
      ∃ c n, ∀ m, n ≤ m → O.value_eq P m v w = .Ok c) :
    Typed O P S C Φ Γ (.Equals a b) .BooleanType :=
  .bin hO strict_equals ha hb fun env hs hφ v w _ _ hv hw => by
    obtain ⟨c, n, hn⟩ := hd env hs hφ v w hv hw
    exact ⟨_, ⟨n, fun m hm => by show boolR _ = _; rw [hn m hm]; rfl⟩, hasType_bool.mpr ⟨_, rfl⟩⟩

/-- The equality of values of a primitive type. -/
theorem Typed.equalsPrim (hO : O.Sound) {A : Ty} (hA : Prim A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.Equals a b) .BooleanType :=
  .equals hO ha hb fun _ _ _ v w hv hw => by
    obtain ⟨c, hc⟩ := value_eq_prim hO hA hv hw
    exact ⟨c, 0, fun m _ => hc m⟩

/-- The maximum of integers. -/
theorem Typed.max (hO : O.Sound) {es : List Expr} (hne : es ≠ [])
    (h : ∀ e ∈ es, Typed O P S C Φ Γ e .IntegerType) :
    Typed O P S C Φ Γ (.Max es) .IntegerType :=
  .op (args := es) (As := es.map fun _ => .IntegerType) (by simp) (by
    intro a A hm
    obtain ⟨ha, hA⟩ := List.of_mem_zip hm
    rw [(List.mem_map.mp hA).choose_spec.2.symm]
    exact h a ha) fun env _ _ vs ⟨n, hn⟩ hts => by
    suffices ∀ vs, vs ≠ [] → ArgsHaveTypes O P env vs (vs.map fun _ => .IntegerType) →
        ∃ i, int_max vs = .Ok (.IntV i) by
      have hl := hts.length_eq
      have hvs : vs ≠ [] := by
        intro h; subst h; simp at hl; exact hne (List.eq_nil_of_length_eq_zero hl.symm)
      have hts' : ArgsHaveTypes O P env vs (vs.map fun _ => .IntegerType) := by
        have : es.map (fun _ => Ty.IntegerType) = vs.map (fun _ => Ty.IntegerType) := by
          rw [List.length_map] at hl; rw [List.map_const', List.map_const', hl]
        rwa [this] at hts
      obtain ⟨i, hi⟩ := this vs hvs hts'
      exact ⟨_, ⟨n, by rw [eval, hn]; exact hi⟩, hasType_int.mpr ⟨_, rfl⟩⟩
    intro vs
    induction vs with
    | nil => intro h; exact (h rfl).elim
    | cons v rest ih =>
      intro _ hts
      cases hts with
      | cons hv hrest =>
        obtain ⟨x, rfl⟩ := hasType_int.mp hv
        cases rest with
        | nil => exact ⟨x, rfl⟩
        | cons w rest' =>
          obtain ⟨y, hy⟩ := ih (by simp) hrest
          exact ⟨_, by simp only [int_max, hy]; rfl⟩

/-- A quantified proposition, which the semantics evaluates to a proposition. -/
theorem Typed.forall_ {ps : List Param} {body : Expr} :
    Typed O P S C Φ Γ (.Forall ps body) .PropType :=
  .op (args := []) (As := []) rfl (by simp) fun env _ _ _ _ _ =>
    ⟨_, ⟨0, by rw [eval]⟩, Oracle.DetA.leaf fun _ _ => rfl⟩

/-- An error, under path conditions that never hold: the type checker's verification condition
that it is unreachable. -/
theorem Typed.error {T : Ty} (h : ∀ env, Sat O P Γ env → Φ env → False) :
    Typed O P S C Φ Γ .Error T :=
  .absurd h


/-- A constructor applied with a size annotation: the value of the constructor, whatever the
size, which is an integer. -/
theorem Typed.sizedADT (hO : O.Sound) {c : Id} {tps : List Ty} {args : List Expr} {size : Expr}
    {T : Ty} (ha : Typed O P S C Φ Γ (.ADT c tps args) T)
    (hs : Typed O P S C Φ Γ size .IntegerType) :
    Typed O P S C Φ Γ (.SizedADT c tps args size) T :=
  .op (args := [.ADT c tps args, size]) (As := [T, .IntegerType]) rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ha
    · exact hs) fun env _ _ vs hvs hts => by
    obtain ⟨v, vs', rfl, ⟨n, hn⟩, hvs'⟩ := evalsList_cons_inv hvs
    obtain ⟨w, _, rfl, ⟨k, hk⟩, -⟩ := evalsList_cons_inv hvs'
    cases hts with
    | cons hT _ =>
      refine ⟨v, ⟨Max.max n k, ?_⟩, hT⟩
      have hn' := eval_mono hO (Int.le_max_left n k) hn
      have hk' := eval_mono hO (Int.le_max_right n k) hk
      rw [eval]; rw [eval] at hn'
      split at hn'
      · rw [hk']
        exact hn'
      · cases hn'
      · cases hn'

end

end Stainless.Typing
