/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Arith

/-!
# Literals, strings and bit-vectors in the judgment

The type checker's rules for the literals of the primitive types (`Typed.char`, `Typed.string`,
`Typed.fraction`, `Typed.bvLit`, `Typed.fpLit`, `Typed.roundingMode`), for the operations on
strings (`Typed.concat`, `Typed.substring`, `Typed.strLength`), and for those on bit-vectors: the
bitwise operations and shifts (`Typed.bvBinary`, `Typed.bvNot`), the casts between widths
(`Typed.bvCast`), signs (`Typed.toSigned`, `Typed.toUnsigned`) and integers (`Typed.bvToInt`,
`Typed.intToBV`). A literal of a character, a string or a bit-vector is typed where it is in its
type's range, which the type checker takes of the literals that the front end builds.
-/

namespace Stainless.Typing
open Stainless.Semantics

theorem bit_and_bounds : ∀ (a b : Int), 0 ≤ a → 0 ≤ b → 0 ≤ bit_and a b ∧ bit_and a b ≤ a
  | a, b, ha, hb => by
    rw [bit_and]
    split
    · omega
    · have := bit_and_bounds (a / 2) (b / 2) (by omega) (by omega)
      have h1 : 0 ≤ bit a ∧ bit a ≤ 1 := by simp only [bit]; omega
      have h2 : 0 ≤ bit b ∧ bit b ≤ 1 := by simp only [bit]; omega
      have h3 : bit a * bit b ≤ bit a := by
        rcases h2 with ⟨h2, h2'⟩
        have : bit b = 0 ∨ bit b = 1 := by omega
        rcases this with h | h <;> simp [h]; omega
      have h4 : 0 ≤ bit a * bit b := Int.mul_nonneg h1.1 h2.1
      have h5 : 2 * (a / 2) + bit a = a := by simp only [bit]; omega
      omega
termination_by a b => a.toNat
decreasing_by omega

theorem pow2_succ {w : Int} (hw : 0 < w) : pow2 w = 2 * pow2 (w - 1) := by
  rw [pow2, dif_neg (by omega)]

theorem pow2_le_one {w : Int} (hw : w ≤ 0) : pow2 w = 1 := by
  rw [pow2, dif_pos hw]

theorem bit_or_bounds : ∀ (a b w : Int), 0 ≤ a → 0 ≤ b → a < pow2 w → b < pow2 w →
    0 ≤ bit_or a b ∧ bit_or a b < pow2 w
  | a, b, w, ha, hb, haw, hbw => by
    rw [bit_or]
    split
    · omega
    · split
      · omega
      · have hw : 0 < w := by
          rcases Int.lt_or_le 0 w with h | h
          · exact h
          · rw [pow2_le_one h] at haw; omega
        rw [pow2_succ hw] at haw hbw ⊢
        have := bit_or_bounds (a / 2) (b / 2) (w - 1) (by omega) (by omega) (by omega)
          (by omega)
        have h1 : 0 ≤ bit a ∧ bit a ≤ 1 := by simp only [bit]; omega
        have h2 : 0 ≤ bit b ∧ bit b ≤ 1 := by simp only [bit]; omega
        have : bit a = 0 ∨ bit a = 1 := by omega
        have : bit b = 0 ∨ bit b = 1 := by omega
        rcases ‹bit a = 0 ∨ bit a = 1› with h | h <;>
          rcases ‹bit b = 0 ∨ bit b = 1› with h' | h' <;> simp [h, h'] <;> omega
termination_by a b w => a.toNat
decreasing_by omega

theorem bit_xor_bounds : ∀ (a b w : Int), 0 ≤ a → 0 ≤ b → a < pow2 w → b < pow2 w →
    0 ≤ bit_xor a b ∧ bit_xor a b < pow2 w
  | a, b, w, ha, hb, haw, hbw => by
    rw [bit_xor]
    split
    · omega
    · split
      · omega
      · have hw : 0 < w := by
          rcases Int.lt_or_le 0 w with h | h
          · exact h
          · rw [pow2_le_one h] at haw; omega
        rw [pow2_succ hw] at haw hbw ⊢
        have := bit_xor_bounds (a / 2) (b / 2) (w - 1) (by omega) (by omega) (by omega)
          (by omega)
        have : 0 ≤ (bit a + bit b) % 2 ∧ (bit a + bit b) % 2 ≤ 1 := by omega
        omega
termination_by a b w => a.toNat
decreasing_by omega

section
variable {O : Oracle} {P : Program}

/-- The bitwise operations and shifts of bit-vectors of one type are of their type. -/
theorem bv_binary_ok (op : BitOp) {env : Env} {s : Bool} {w : Int} {v u : Value}
    (hv : HasType O P env v (.BVType s w)) (hu : HasType O P env u (.BVType s w)) :
    ∃ r, bv_binary op v u = .Ok r ∧ HasType O P env r (.BVType s w) := by
  obtain ⟨x, rfl, hx0, hx1⟩ := hasType_bv.mp hv
  obtain ⟨y, rfl, hy0, hy1⟩ := hasType_bv.mp hu
  simp only [bv_binary, same_bv, decide_true, Bool.and_self, ↓reduceDIte]
  refine ⟨_, rfl, ?_⟩
  cases op with
  | AndOp =>
    have := bit_and_bounds x y hx0 hy0
    exact hasType_bv.mpr ⟨_, rfl, this.1, by omega⟩
  | OrOp =>
    have := bit_or_bounds x y w hx0 hy0 hx1 hy1
    exact hasType_bv.mpr ⟨_, rfl, this.1, this.2⟩
  | XorOp =>
    have := bit_xor_bounds x y w hx0 hy0 hx1 hy1
    exact hasType_bv.mpr ⟨_, rfl, this.1, this.2⟩
  | ShiftLeftOp => exact hasType_bvV
  | AShiftRightOp => exact hasType_bvV
  | LShiftRightOp =>
    have hk := pow2_pos (shift_amount w y)
    refine hasType_bv.mpr ⟨_, rfl, Int.ediv_nonneg hx0 (by omega), ?_⟩
    have : x / pow2 (shift_amount w y) ≤ x := Int.ediv_le_self _ hx0
    omega

theorem strict_bvAnd : BinStrict O P .BVAnd (fun _ => bv_binary .AndOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_bvOr : BinStrict O P .BVOr (fun _ => bv_binary .OrOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_bvXor : BinStrict O P .BVXor (fun _ => bv_binary .XorOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_bvShl : BinStrict O P .BVShiftLeft (fun _ => bv_binary .ShiftLeftOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_bvAShr : BinStrict O P .BVAShiftRight (fun _ => bv_binary .AShiftRightOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_bvLShr : BinStrict O P .BVLShiftRight (fun _ => bv_binary .LShiftRightOp) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]

theorem strict_bvNot : UnStrict O P .BVNot (fun _ v => match v with
    | .BVV s w x => .Ok (.BVV s w (pow2 w - 1 - x)) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_bvCast (w : Int) : UnStrict O P (.BVWideningCast · w) (fun _ v => bv_cast v w) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_bvNarrow (w : Int) :
    UnStrict O P (.BVNarrowingCast · w) (fun _ v => bv_cast v w) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_toSigned : UnStrict O P .BVUnsignedToSigned (fun _ v => match v with
    | .BVV false w x => .Ok (.BVV true w x) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_toUnsigned : UnStrict O P .BVSignedToUnsigned (fun _ v => match v with
    | .BVV true w x => .Ok (.BVV false w x) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_bvToInt : UnStrict O P .BVToInt (fun _ v => match v with
    | .BVV s w x => .Ok (.IntV (bv_int s w x)) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; try (cases v <;> rfl)

theorem strict_intToBV (w : Int) (s : Bool) : UnStrict O P (.IntToBV w s) (fun _ v => match v with
    | .IntV i => .Ok (bv s w i) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval]; simp only [eval_int, ha]; cases v <;> rfl

theorem strict_strLength : UnStrict O P .StringLength (fun _ v => match v with
    | .StringV cs => .Ok (.IntV (length cs)) | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval]; simp only [eval_string, ha]; cases v <;> rfl

theorem strict_concat : BinStrict O P .StringConcat (fun _ v u => match v, u with
    | .StringV a, .StringV b => .Ok (.StringV (append_chars a b)) | _, _ => .Stuck) := by
  intro _ _ _ _ v u ha hb; rw [eval]; simp only [eval_string, ha, hb]
  cases v <;> cases u <;> rfl

theorem strict_substring : TernStrict O P .SubString (fun _ v i j => match v, i, j with
    | .StringV cs, .IntV b, .IntV c =>
      if b < 0 ∨ c ≤ b then .Ok (.StringV []) else .Ok (.StringV (take (c - b) (drop b cs)))
    | _, _, _ => .Stuck) := by
  intro _ _ _ _ _ v i j ha hb hc; rw [eval]; simp only [eval_string, eval_int, ha, hb, hc]
  cases v <;> cases i <;> cases j <;> first | rfl | (simp only []; split <;> rfl)

theorem valid_chars_append : ∀ {xs ys : List Int}, valid_chars xs = true →
    valid_chars ys = true → valid_chars (append_chars xs ys) = true
  | [], _, _, h => by simpa [append_chars] using h
  | x :: xs, ys, hx, hy => by
    simp only [valid_chars, append_chars, Bool.and_eq_true, decide_eq_true_eq] at hx ⊢
    exact ⟨hx.1, valid_chars_append hx.2 hy⟩

theorem valid_chars_drop : ∀ (n : Int) {xs : List Int}, valid_chars xs = true →
    valid_chars (drop n xs) = true
  | _, [], _ => by rw [drop]; split <;> simp [valid_chars]
  | n, x :: xs, h => by
    rw [drop]
    split
    · exact h
    · simp only [valid_chars, Bool.and_eq_true] at h
      exact valid_chars_drop (n - 1) h.2
termination_by n xs => xs.length

theorem valid_chars_take : ∀ (n : Int) {xs : List Int}, valid_chars xs = true →
    valid_chars (take n xs) = true
  | _, [], _ => by rw [take]; split <;> simp [valid_chars]
  | n, x :: xs, h => by
    rw [take]
    split
    · simp [valid_chars]
    · simp only [valid_chars, Bool.and_eq_true] at h ⊢
      exact ⟨h.1, valid_chars_take (n - 1) h.2⟩
termination_by n xs => xs.length

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}
  {a b c : Expr}

theorem Typed.lit {e : Expr} {v : Value} {T : Ty} (he : ∀ fuel env, eval O.lowA P true fuel env e = .Ok v)
    (hv : ∀ env, HasType O P env v T) : Typed O P S C Φ Γ e T :=
  .op (args := []) (As := []) rfl (by simp) fun env _ _ _ _ _ => ⟨v, ⟨0, he 0 env⟩, hv env⟩

/-- A character literal in the range of characters. -/
theorem Typed.char {i : Int} (h0 : 0 ≤ i) (h1 : i < 65536) :
    Typed O P S C Φ Γ (.CharLiteral i) .CharType :=
  .lit (fun _ _ => by rw [eval]) fun _ => hasType_char.mpr ⟨_, rfl, h0, h1⟩

/-- A string literal of valid characters. -/
theorem Typed.string {cs : List Int} (h : valid_chars cs = true) :
    Typed O P S C Φ Γ (.StringLiteral cs) .StringType :=
  .lit (fun _ _ => by rw [eval]) fun _ => hasType_string.mpr ⟨_, rfl, h⟩

/-- A bit-vector literal in the range of its width. -/
theorem Typed.bvLit {s : Bool} {w x : Int} (h0 : 0 ≤ x) (h1 : x < pow2 w) :
    Typed O P S C Φ Γ (.BVLiteral s w x) (.BVType s w) :=
  .lit (fun _ _ => by rw [eval]) fun _ => hasType_bv.mpr ⟨_, rfl, h0, h1⟩

/-- A fraction literal whose denominator isn't zero. -/
theorem Typed.fraction {n d : Int} (hd : d ≠ 0) :
    Typed O P S C Φ Γ (.FractionLiteral n d) .RealType := by
  obtain ⟨n', d', h, -⟩ := real_ok (n := n) hd
  exact .lit (fun _ _ => by rw [eval]; exact h) fun _ => hasType_realV hd h

/-- The rounding modes. -/
theorem Typed.roundingMode {e : Expr} {m : RoundingMode}
    (he : ∀ fuel env, eval O.lowA P true fuel env e = .Ok (.RoundingModeV m)) :
    Typed O P S C Φ Γ e .RoundingModeType :=
  .lit he fun _ => Prim.rounding.hasType_iff.mpr rfl

theorem Typed.rne : Typed O P S C Φ Γ .RoundNearestTiesToEven .RoundingModeType :=
  .roundingMode fun _ _ => by rw [eval]
theorem Typed.rna : Typed O P S C Φ Γ .RoundNearestTiesToAway .RoundingModeType :=
  .roundingMode fun _ _ => by rw [eval]
theorem Typed.rtp : Typed O P S C Φ Γ .RoundTowardPositive .RoundingModeType :=
  .roundingMode fun _ _ => by rw [eval]
theorem Typed.rtn : Typed O P S C Φ Γ .RoundTowardNegative .RoundingModeType :=
  .roundingMode fun _ _ => by rw [eval]
theorem Typed.rtz : Typed O P S C Φ Γ .RoundTowardZero .RoundingModeType :=
  .roundingMode fun _ _ => by rw [eval]

/-- The concatenation of strings. -/
theorem Typed.concat (hO : O.Sound) (ha : Typed O P S C Φ Γ a .StringType)
    (hb : Typed O P S C Φ Γ b .StringType) : Typed O P S C Φ Γ (.StringConcat a b) .StringType :=
  .bin hO strict_concat ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨xs, rfl, hx⟩ := hasType_string.mp hv
    obtain ⟨ys, rfl, hy⟩ := hasType_string.mp hw
    exact ⟨_, Eventually.pure rfl, hasType_string.mpr ⟨_, rfl, valid_chars_append hx hy⟩⟩

/-- A substring of a string between integers. -/
theorem Typed.substring (hO : O.Sound) (ha : Typed O P S C Φ Γ a .StringType)
    (hb : Typed O P S C Φ Γ b .IntegerType) (hc : Typed O P S C Φ Γ c .IntegerType) :
    Typed O P S C Φ Γ (.SubString a b c) .StringType :=
  .tern hO strict_substring ha hb hc fun _ _ _ _ _ _ _ _ _ hu hv hw => by
    obtain ⟨xs, rfl, hx⟩ := hasType_string.mp hu
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    obtain ⟨j, rfl⟩ := hasType_int.mp hw
    by_cases h : i < 0 ∨ j ≤ i
    · exact ⟨_, Eventually.pure (if_pos h), hasType_string.mpr ⟨_, rfl, rfl⟩⟩
    · exact ⟨_, Eventually.pure (if_neg h), hasType_string.mpr
        ⟨_, rfl, valid_chars_take _ (valid_chars_drop _ hx)⟩⟩

/-- The length of a string. -/
theorem Typed.strLength (hO : O.Sound) (ha : Typed O P S C Φ Γ a .StringType) :
    Typed O P S C Φ Γ (.StringLength a) .IntegerType :=
  .un hO strict_strLength ha fun _ _ _ _ _ hv => by
    obtain ⟨xs, rfl, -⟩ := hasType_string.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_int.mpr ⟨_, rfl⟩⟩

/-- The bitwise operations and shifts of bit-vectors. -/
theorem Typed.bvBinary (hO : O.Sound) {mk : Expr → Expr → Expr} {op : BitOp}
    (hs : BinStrict O P mk (fun _ => bv_binary op)) {s : Bool} {w : Int}
    (ha : Typed O P S C Φ Γ a (.BVType s w)) (hb : Typed O P S C Φ Γ b (.BVType s w)) :
    Typed O P S C Φ Γ (mk a b) (.BVType s w) :=
  .bin hO hs ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨r, h, ht⟩ := bv_binary_ok op hv hw
    exact ⟨r, Eventually.pure h, ht⟩

/-- The complement of a bit-vector. -/
theorem Typed.bvNot (hO : O.Sound) {s : Bool} {w : Int} (ha : Typed O P S C Φ Γ a (.BVType s w)) :
    Typed O P S C Φ Γ (.BVNot a) (.BVType s w) :=
  .un hO strict_bvNot ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, h0, h1⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bv.mpr ⟨_, rfl, by omega, by omega⟩⟩

/-- The casts of bit-vectors to other widths, which the type checker allows to wider widths for
`BVWideningCast` and narrower ones for `BVNarrowingCast`. -/
theorem Typed.bvCast (hO : O.Sound) {mk : Expr → Expr} {s : Bool} {w w' : Int}
    (hs : UnStrict O P mk (fun _ v => bv_cast v w')) (ha : Typed O P S C Φ Γ a (.BVType s w)) :
    Typed O P S C Φ Γ (mk a) (.BVType s w') :=
  .un hO hs ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bvV⟩

/-- The reading of an unsigned bit-vector as a signed one. -/
theorem Typed.toSigned (hO : O.Sound) {w : Int} (ha : Typed O P S C Φ Γ a (.BVType false w)) :
    Typed O P S C Φ Γ (.BVUnsignedToSigned a) (.BVType true w) :=
  .un hO strict_toSigned ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, h0, h1⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bv.mpr ⟨_, rfl, h0, h1⟩⟩

/-- The reading of a signed bit-vector as an unsigned one. -/
theorem Typed.toUnsigned (hO : O.Sound) {w : Int} (ha : Typed O P S C Φ Γ a (.BVType true w)) :
    Typed O P S C Φ Γ (.BVSignedToUnsigned a) (.BVType false w) :=
  .un hO strict_toUnsigned ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, h0, h1⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bv.mpr ⟨_, rfl, h0, h1⟩⟩

/-- A bit-vector as an integer. -/
theorem Typed.bvToInt (hO : O.Sound) {s : Bool} {w : Int}
    (ha : Typed O P S C Φ Γ a (.BVType s w)) : Typed O P S C Φ Γ (.BVToInt a) .IntegerType :=
  .un hO strict_bvToInt ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_int.mpr ⟨_, rfl⟩⟩

/-- An integer as a bit-vector, modulo its range. -/
theorem Typed.intToBV (hO : O.Sound) {s : Bool} {w : Int}
    (ha : Typed O P S C Φ Γ a .IntegerType) : Typed O P S C Φ Γ (.IntToBV w s a) (.BVType s w) :=
  .un hO (strict_intToBV w s) ha fun _ _ _ _ _ hv => by
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_bvV⟩

end

end Stainless.Typing
