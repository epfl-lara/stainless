/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Bags

/-!
# Floating-point numbers in the judgment

The values of `FPType e s` are the bit patterns of `e + s` bits in their canonical form, where
every NaN is the one NaN (`FPOk`). The type checker's rules for floating-point numbers:

- the comparisons and the classes of a number, which are Booleans (`Typed.fpEquals`,
  `Typed.fpLessThan`, `Typed.fpGreaterThan`, `Typed.fpLessEquals`, `Typed.fpGreaterEquals`,
  `Typed.fpClass` for `isZero`, `isInfinite`, `isNaN`, `isNegative` and `isPositive`);
- the conversion to a bit-vector, which is a bit-vector of its width (`Typed.fpToBV`);
- the arithmetic operations, negation and the absolute value (`Typed.fpArith`, `Typed.fpMinMax`,
  `Typed.fpNeg`, `Typed.fpAbs`), which take as a premise that the operation on the encodings
  maps canonical patterns of the format to canonical patterns of the format. That the rounding
  of the semantics does so is a property of its encoding functions, which isn't proved here.
-/

namespace Stainless.Typing
open Stainless.Semantics

/-- A canonical bit pattern of the format of `e` exponent bits and `s` significand bits. -/
def FPOk (e s x : Int) : Prop := 0 ≤ x ∧ x < pow2 (e + s) ∧ x = fp_canonical e s x

section
variable {O : Oracle} {P : Program}

theorem hasType_fp {env : Env} {v : Value} {e s : Int} :
    HasType O P env v (.FPType e s) ↔ ∃ x, v = .FPV e s x ∧ FPOk e s x := by
  rw [Prim.fp.hasType_iff]
  cases v <;> simp [prim_has_type, FPOk]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩; exact ⟨_, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩
  · rintro ⟨_, ⟨rfl, rfl, rfl⟩, h1, h2, h3⟩; exact ⟨⟨rfl, rfl⟩, ⟨h1, h2⟩, h3⟩

theorem fp_rel_ok (rel : FPRel) (e s x y : Int) :
    ∃ b, fp_rel rel (.FPV e s x) (.FPV e s y) = .Ok (.BoolV b) := by
  unfold fp_rel
  simp only [and_self, ↓reduceDIte]
  split
  · exact ⟨_, rfl⟩
  · cases rel <;> exact ⟨_, rfl⟩

theorem fp_class_ok (k : FPClass) (e s x : Int) :
    ∃ b, fp_class k (.FPV e s x) = .Ok (.BoolV b) := by
  unfold fp_class
  cases k <;> exact ⟨_, rfl⟩

theorem strict_fpRel (rel : FPRel) (swap : Bool) (mk : Expr → Expr → Expr)
    (he : ∀ fuel env a b, eval O P fuel env (mk a b) =
      (match eval O P fuel env a with
      | .Ok v => (match eval O P fuel env b with
        | .Ok w => (if swap then fp_rel rel w v else fp_rel rel v w)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    BinStrict O P mk (fun _ v w => if swap then fp_rel rel w v else fp_rel rel v w) := by
  intro _ _ _ _ v w ha hb
  rw [he, ha, hb]

theorem strict_fpClass (k : FPClass) (mk : Expr → Expr)
    (he : ∀ fuel env a, eval O P fuel env (mk a) =
      (match eval O P fuel env a with
      | .Ok v => fp_class k v | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    UnStrict O P mk (fun _ v => fp_class k v) := by
  intro _ _ _ v ha
  rw [he, ha]

theorem strict_fpBinary (op : FPOp) (mk : Expr → Expr → Expr → Expr)
    (he : ∀ fuel env r a b, eval O P fuel env (mk r a b) =
      (match eval_rm O P fuel env r with
      | .Ok m => (match eval O P fuel env a with
        | .Ok v => (match eval O P fuel env b with
          | .Ok w => fp_binary op m v w
          | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    TernStrict O P mk (fun _ r v w => match r with
      | .RoundingModeV m => fp_binary op m v w | _ => .Stuck) := by
  intro _ _ _ _ _ u v w ha hb hc
  rw [he]; simp only [eval_rm, ha, hb, hc]
  cases u <;> rfl

theorem strict_fpMinMax (op : FPOp) (mk : Expr → Expr → Expr)
    (he : ∀ fuel env a b, eval O P fuel env (mk a b) =
      (match eval O P fuel env a with
      | .Ok v => (match eval O P fuel env b with
        | .Ok w => fp_binary op .RNE v w
        | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
      | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)) :
    BinStrict O P mk (fun _ v w => fp_binary op .RNE v w) := by
  intro _ _ _ _ v w ha hb
  rw [he, ha, hb]

theorem strict_fpNeg : UnStrict O P .FPUMinus (fun _ v => match v with
    | .FPV e s x => .Ok (.FPV e s (fp_neg e s x)) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; cases v <;> rfl

theorem strict_fpAbs : UnStrict O P .FPAbs (fun _ v => match v with
    | .FPV e s x => .Ok (.FPV e s (fp_abs e s x)) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; cases v <;> rfl

theorem strict_fpToBV (w : Int) (sg : Bool) : BinStrict O P (.FPToBV w sg) (fun _ r v =>
    match r, v with
    | .RoundingModeV m, .FPV e s x =>
      .Ok (bv sg w (fp_to_int m e s x
        (if sg = true then 0 - pow2 (w - 1) else 0)
        (if sg = true then pow2 (w - 1) - 1 else pow2 w - 1)))
    | _, _ => .Stuck) := by
  intro _ _ _ _ r v ha hb
  rw [eval]; simp only [eval_rm, ha, hb]
  cases r <;> (try rfl) <;> cases v <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

/-- A comparison of numbers of one format. -/
theorem Typed.fpRel (hO : O.Sound) {rel : FPRel} {swap : Bool} {mk : Expr → Expr → Expr}
    (hs : BinStrict O P mk (fun _ v w => if swap then fp_rel rel w v else fp_rel rel v w))
    {a b : Expr} {e s : Int} (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (mk a b) .BooleanType :=
  .bin hO hs ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨x, rfl, -⟩ := hasType_fp.mp hv
    obtain ⟨y, rfl, -⟩ := hasType_fp.mp hw
    cases swap
    · obtain ⟨c, hc⟩ := fp_rel_ok rel e s x y
      exact ⟨_, Eventually.pure (by simp only [Bool.false_eq_true, ↓reduceIte]; exact hc),
        hasType_bool.mpr ⟨_, rfl⟩⟩
    · obtain ⟨c, hc⟩ := fp_rel_ok rel e s y x
      exact ⟨_, Eventually.pure (by simp only [↓reduceIte]; exact hc),
        hasType_bool.mpr ⟨_, rfl⟩⟩

theorem Typed.fpEquals (hO : O.Sound) {a b : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPEquals a b) .BooleanType :=
  .fpRel hO (strict_fpRel .FPEqRel false _ fun _ _ _ _ => by rw [eval]; rfl) ha hb

theorem Typed.fpLessThan (hO : O.Sound) {a b : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPLessThan a b) .BooleanType :=
  .fpRel hO (strict_fpRel .FPLtRel false _ fun _ _ _ _ => by rw [eval]; rfl) ha hb

theorem Typed.fpGreaterThan (hO : O.Sound) {a b : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPGreaterThan a b) .BooleanType :=
  .fpRel hO (strict_fpRel .FPLtRel true _ fun _ _ _ _ => by rw [eval]; rfl) ha hb

theorem Typed.fpLessEquals (hO : O.Sound) {a b : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPLessEquals a b) .BooleanType :=
  .fpRel hO (strict_fpRel .FPLeRel false _ fun _ _ _ _ => by rw [eval]; rfl) ha hb

theorem Typed.fpGreaterEquals (hO : O.Sound) {a b : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPGreaterEquals a b) .BooleanType :=
  .fpRel hO (strict_fpRel .FPLeRel true _ fun _ _ _ _ => by rw [eval]; rfl) ha hb

/-- A class of a number: `isZero`, `isInfinite`, `isNaN`, `isNegative` or `isPositive`. -/
theorem Typed.fpClass (hO : O.Sound) {k : FPClass} {mk : Expr → Expr}
    (hs : UnStrict O P mk (fun _ v => fp_class k v)) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (mk a) .BooleanType :=
  .un hO hs ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, -⟩ := hasType_fp.mp hv
    obtain ⟨c, hc⟩ := fp_class_ok k e s x
    exact ⟨_, Eventually.pure hc, hasType_bool.mpr ⟨_, rfl⟩⟩

theorem Typed.fpIsZero (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPIsZero a) .BooleanType :=
  .fpClass hO (strict_fpClass .ZeroClass _ fun _ _ _ => by rw [eval]; try rfl) ha

theorem Typed.fpIsInfinite (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.FPIsInfinite a) .BooleanType :=
  .fpClass hO (strict_fpClass .InfiniteClass _ fun _ _ _ => by rw [eval]; try rfl) ha

theorem Typed.fpIsNaN (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPIsNaN a) .BooleanType :=
  .fpClass hO (strict_fpClass .NaNClass _ fun _ _ _ => by rw [eval]; try rfl) ha

theorem Typed.fpIsNegative (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.FPIsNegative a) .BooleanType :=
  .fpClass hO (strict_fpClass .NegativeClass _ fun _ _ _ => by rw [eval]; try rfl) ha

theorem Typed.fpIsPositive (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.FPIsPositive a) .BooleanType :=
  .fpClass hO (strict_fpClass .PositiveClass _ fun _ _ _ => by rw [eval]; try rfl) ha

/-- The conversion of a number to a bit-vector. -/
theorem Typed.fpToBV (hO : O.Sound) {r a : Expr} {w e s : Int} {sg : Bool}
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.FPToBV w sg r a) (.BVType sg w) :=
  .bin hO (strict_fpToBV w sg) hr ha fun _ _ _ u v _ _ hu hv => by
    obtain ⟨m, rfl⟩ : ∃ m, u = .RoundingModeV m := by
      have := (Prim.hasType_iff Prim.rounding).mp hu
      cases u <;> simp [prim_has_type] at this ⊢
    obtain ⟨x, rfl, -⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bvV⟩

/-- An arithmetic operation of a rounding mode (`+`, `-`, `*` or `/`), where the operation on
the encodings keeps them canonical patterns of the format. -/
theorem Typed.fpArith (hO : O.Sound) {op : FPOp} {mk : Expr → Expr → Expr → Expr}
    (hs : TernStrict O P mk (fun _ r v w => match r with
      | .RoundingModeV m => fp_binary op m v w | _ => .Stuck))
    {r a b : Expr} {e s : Int}
    (hok : ∀ m x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op op m e s x y))
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (mk r a b) (.FPType e s) :=
  .tern hO hs hr ha hb fun _ _ _ u v w _ _ _ hu hv hw => by
    obtain ⟨m, rfl⟩ : ∃ m, u = .RoundingModeV m := by
      have := (Prim.hasType_iff Prim.rounding).mp hu
      cases u <;> simp [prim_has_type] at this ⊢
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    obtain ⟨y, rfl, hy⟩ := hasType_fp.mp hw
    exact ⟨_, Eventually.pure (by simp [fp_binary]), hasType_fp.mpr ⟨_, rfl, hok m x y hx hy⟩⟩

theorem Typed.fpAdd (hO : O.Sound) {r a b : Expr} {e s : Int}
    (hok : ∀ m x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPAddOp m e s x y))
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPAdd r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPAddOp _ fun _ _ _ _ _ => by rw [eval]; try rfl) hok hr ha hb

theorem Typed.fpSub (hO : O.Sound) {r a b : Expr} {e s : Int}
    (hok : ∀ m x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPSubOp m e s x y))
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPSub r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPSubOp _ fun _ _ _ _ _ => by rw [eval]; try rfl) hok hr ha hb

theorem Typed.fpMul (hO : O.Sound) {r a b : Expr} {e s : Int}
    (hok : ∀ m x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPMulOp m e s x y))
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPMul r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPMulOp _ fun _ _ _ _ _ => by rw [eval]; try rfl) hok hr ha hb

theorem Typed.fpDiv (hO : O.Sound) {r a b : Expr} {e s : Int}
    (hok : ∀ m x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPDivOp m e s x y))
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPDiv r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPDivOp _ fun _ _ _ _ _ => by rw [eval]; try rfl) hok hr ha hb

/-- The least or greatest of two numbers, where the operation on the encodings keeps them
canonical patterns of the format. -/
theorem Typed.fpMinMax (hO : O.Sound) {op : FPOp} {mk : Expr → Expr → Expr}
    (hs : BinStrict O P mk (fun _ v w => fp_binary op .RNE v w)) {a b : Expr} {e s : Int}
    (hok : ∀ x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op op .RNE e s x y))
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (mk a b) (.FPType e s) :=
  .bin hO hs ha hb fun _ _ _ v w _ _ hv hw => by
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    obtain ⟨y, rfl, hy⟩ := hasType_fp.mp hw
    exact ⟨_, Eventually.pure (by simp [fp_binary]), hasType_fp.mpr ⟨_, rfl, hok x y hx hy⟩⟩

theorem Typed.fpMax (hO : O.Sound) {a b : Expr} {e s : Int}
    (hok : ∀ x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPMaxOp .RNE e s x y))
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPMax a b) (.FPType e s) :=
  .fpMinMax hO (strict_fpMinMax .FPMaxOp _ fun _ _ _ _ => by rw [eval]; try rfl) hok ha hb

theorem Typed.fpMin (hO : O.Sound) {a b : Expr} {e s : Int}
    (hok : ∀ x y, FPOk e s x → FPOk e s y → FPOk e s (fp_op .FPMinOp .RNE e s x y))
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPMin a b) (.FPType e s) :=
  .fpMinMax hO (strict_fpMinMax .FPMinOp _ fun _ _ _ _ => by rw [eval]; try rfl) hok ha hb

/-- The negation of a number, where it keeps the encodings canonical patterns of the format. -/
theorem Typed.fpNeg (hO : O.Sound) {a : Expr} {e s : Int}
    (hok : ∀ x, FPOk e s x → FPOk e s (fp_neg e s x))
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPUMinus a) (.FPType e s) :=
  .un hO strict_fpNeg ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, hok x hx⟩⟩

/-- The absolute value of a number, where it keeps the encodings canonical patterns of the
format. -/
theorem Typed.fpAbs (hO : O.Sound) {a : Expr} {e s : Int}
    (hok : ∀ x, FPOk e s x → FPOk e s (fp_abs e s x))
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPAbs a) (.FPType e s) :=
  .un hO strict_fpAbs ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, hok x hx⟩⟩

end

end Stainless.Typing
