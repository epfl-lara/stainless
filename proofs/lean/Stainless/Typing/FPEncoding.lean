/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.FloatingPoint

/-!
# The encoding of floating-point numbers

The semantics' floating-point operations return canonical bit patterns of their format
(`FPOk`), for a format of at least two exponent bits and two significand bits (`FPFormat`):
rounding a rational number (`fp_round_ok`) packs a significand of at most `s + 1` bits, which
the choice of the exponent (`rat_ilog2`, `ilog2_bound`) bounds, and the square root's significand
is bounded by the integer square root's (`isqrt_bound`). Negation flips the sign bit, which
keeps the exponent and the fraction (`fp_nan_shift`).

With these, the type checker's rules for the operations that return numbers need no premise
beyond the format: the arithmetic operations (`Typed.fpAdd`, `Typed.fpSub`, `Typed.fpMul`,
`Typed.fpDiv`), the least and greatest of two numbers (`Typed.fpMin`, `Typed.fpMax`), negation
and the absolute value (`Typed.fpNeg`, `Typed.fpAbs`), the fused multiplication and addition
(`Typed.fpFMA`), the square root (`Typed.fpSqrt`), the rounding to an integral number
(`Typed.fpRound`), the casts from numbers of any format, bit-vectors and reals
(`Typed.fpCast`) and the number of a bit pattern (`Typed.fpFromBinary`). The conversion to a
real (`Typed.fpToReal`) takes as its verification condition that the number is neither a NaN
nor an infinity.
-/

namespace Stainless.Typing
open Stainless.Semantics

/-! ## Powers of two -/

theorem pow2_add : ∀ (k : Nat) (a b : Int), a.toNat = k → 0 ≤ a → 0 ≤ b →
    pow2 (a + b) = pow2 a * pow2 b
  | 0, a, b, h, ha, _ => by
    have : a = 0 := by omega
    subst this; rw [pow2_le_one (Int.le_refl 0)]; simp
  | k + 1, a, b, h, ha, hb => by
    rw [pow2_succ (by omega : 0 < a + b), pow2_succ (by omega : 0 < a),
      show a + b - 1 = (a - 1) + b by omega, pow2_add k (a - 1) b (by omega) (by omega) hb]
    rw [Int.mul_assoc]

theorem pow2_add' {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : pow2 (a + b) = pow2 a * pow2 b :=
  pow2_add _ a b rfl ha hb

theorem pow2_mono {a b : Int} (h : a ≤ b) : pow2 a ≤ pow2 b := by
  rcases Int.lt_or_le a 0 with ha | ha
  · rw [pow2_le_one (by omega)]; have := pow2_pos b; omega
  · rw [show b = a + (b - a) by omega, pow2_add' ha (by omega)]
    have := pow2_pos a
    have h1 : 1 ≤ pow2 (b - a) := pow2_pos _
    calc pow2 a = pow2 a * 1 := by simp
      _ ≤ pow2 a * pow2 (b - a) := Int.mul_le_mul_of_nonneg_left h1 (by omega)

/-! ## Bit lengths and the binary logarithm of a rational -/

theorem bitlen_nonneg : ∀ (k : Nat) (n : Int), n.toNat = k → 0 ≤ bitlen n
  | 0, n, h => by rw [bitlen]; split <;> omega
  | k + 1, n, h => by
    rw [bitlen]; split
    · omega
    · have := bitlen_nonneg (n / 2).toNat (n / 2) rfl; omega

theorem lt_pow2_bitlen : ∀ (k : Nat) (n : Int), n.toNat = k → 0 ≤ n → n < pow2 (bitlen n)
  | 0, n, h, hn => by
    have : n = 0 := by omega
    subst this; rw [bitlen, dif_pos (Int.le_refl 0), pow2_le_one (Int.le_refl 0)]; omega
  | k + 1, n, h, hn => by
    rw [bitlen, dif_neg (by omega)]
    have ih := lt_pow2_bitlen (n / 2).toNat (n / 2) rfl (by omega)
    have hb := bitlen_nonneg (n / 2).toNat (n / 2) rfl
    rw [show 1 + bitlen (n / 2) = bitlen (n / 2) + 1 by omega,
      pow2_succ (by omega), show bitlen (n / 2) + 1 - 1 = bitlen (n / 2) by omega]
    omega

theorem pow2_bitlen_le :
    ∀ (k : Nat) (n : Int), n.toNat = k → 0 < n → pow2 (bitlen n - 1) ≤ n
  | 0, n, h, hn => by omega
  | k + 1, n, h, hn => by
    rw [bitlen, dif_neg (by omega)]
    rcases Int.lt_or_le (n / 2) 1 with h2 | h2
    · have : n / 2 = 0 := by omega
      rw [this, bitlen, dif_pos (Int.le_refl 0), show 1 + 0 - 1 = (0 : Int) by omega,
        pow2_le_one (Int.le_refl 0)]
      omega
    · have ih := pow2_bitlen_le (n / 2).toNat (n / 2) rfl (by omega)
      have hb := bitlen_nonneg (n / 2).toNat (n / 2) rfl
      have hb1 : 1 ≤ bitlen (n / 2) := by
        rcases Int.lt_or_le (bitlen (n / 2)) 1 with h3 | h3
        · rw [pow2_le_one (by omega)] at ih
          have := lt_pow2_bitlen (n / 2).toNat (n / 2) rfl (by omega)
          rw [pow2_le_one (by omega)] at this; omega
        · exact h3
      rw [show 1 + bitlen (n / 2) - 1 = bitlen (n / 2) by omega, pow2_succ (by omega)]
      omega

/-- `n / d < 2^j`, for `d > 0`, without fractional powers. -/
def RatBelow (n d j : Int) : Prop :=
  if 0 ≤ j then n < d * pow2 j else n * pow2 (-j) < d

theorem ratBelow_mono {n d j j' : Int} (hn : 0 ≤ n) (hd : 0 < d) (h : RatBelow n d j)
    (hj : j ≤ j') : RatBelow n d j' := by
  unfold RatBelow at h ⊢
  have hp := pow2_pos
  split at h <;> split
  · exact Int.lt_of_lt_of_le h (Int.mul_le_mul_of_nonneg_left (pow2_mono hj) (by omega))
  · omega
  · have h1 : n ≤ n * pow2 (-j) := by
      have := hp (-j); calc n = n * 1 := by simp
        _ ≤ n * pow2 (-j) := Int.mul_le_mul_of_nonneg_left (by omega) hn
    have h2 : d ≤ d * pow2 j' := by
      have := hp j'; calc d = d * 1 := by simp
        _ ≤ d * pow2 j' := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    omega
  · exact Int.lt_of_le_of_lt (Int.mul_le_mul_of_nonneg_left (pow2_mono (by omega)) hn) h

theorem ilog2_bound {n d : Int} (hn : 0 ≤ n) (hd : 0 < d) :
    RatBelow n d (rat_ilog2 (.Rat n d) + 1) := by
  have hbn := lt_pow2_bitlen _ n rfl hn
  have hbd := pow2_bitlen_le _ d rfl hd
  have hbd0 := bitlen_nonneg _ d rfl
  have hbn0 := bitlen_nonneg _ n rfl
  have hbd1 : 1 ≤ bitlen d := by
    rcases Int.lt_or_le (bitlen d) 1 with h | h
    · have := lt_pow2_bitlen _ d rfl (by omega); rw [pow2_le_one (by omega)] at this; omega
    · exact h
  unfold rat_ilog2 RatBelow
  dsimp only
  split
  · split
    · rw [if_neg (by omega),
        show -(bitlen n - bitlen d - 1 + 1) = 0 - (bitlen n - bitlen d) by omega]
      assumption
    · rename_i hk _
      by_cases h0 : bitlen n - bitlen d + 1 = 0
      · rw [if_pos (by omega), h0, pow2_le_one (Int.le_refl 0)]
        rw [show bitlen n = bitlen d - 1 by omega] at hbn
        omega
      · rw [if_neg (by omega)]
        have e1 : pow2 (bitlen d - 1) = pow2 (bitlen n) * pow2 (-(bitlen n - bitlen d + 1)) := by
          rw [← pow2_add' hbn0 (by omega)]; congr 1; omega
        have hq := pow2_pos (-(bitlen n - bitlen d + 1))
        have := Int.mul_lt_mul_of_pos_right hbn hq
        rw [← e1] at this
        omega
  · split
    · rw [if_pos (by omega), show bitlen n - bitlen d - 1 + 1 = bitlen n - bitlen d by omega]
      assumption
    · rw [if_pos (by omega)]
      have e1 : pow2 (bitlen n) = pow2 (bitlen d - 1) * pow2 (bitlen n - bitlen d + 1) := by
        rw [← pow2_add' (by omega) (by omega)]; congr 1; omega
      have hq := pow2_pos (bitlen n - bitlen d + 1)
      have := Int.mul_le_mul_of_nonneg_right hbd (by omega : 0 ≤ pow2 (bitlen n - bitlen d + 1))
      rw [← e1] at this
      omega


theorem scaled_bound {n d j p : Int} (hn : 0 ≤ n) (hd : 0 ≤ d) (h : 0 < d → RatBelow n d j)
    (hjp : 0 ≤ j + p) {sn sd : Int} (hs : scaled n d p = .Rat sn sd) :
    0 ≤ sn / sd ∧ sn / sd < pow2 (j + p) := by
  have hP := pow2_pos (j + p)
  rcases Int.lt_or_le 0 d with hd0 | hd0
  · have hb := h hd0
    unfold RatBelow at hb
    unfold scaled at hs
    split at hs
    · cases hs
      have hq := pow2_pos (0 - p)
      have hsd : 0 < d * pow2 (0 - p) := Int.mul_pos hd0 hq
      have hlt : n < pow2 (j + p) * (d * pow2 (0 - p)) := by
        split at hb
        · have e1 : pow2 j = pow2 (0 - p) * pow2 (j + p) := by
            rw [← pow2_add' (by omega) hjp]; congr 1; omega
          rw [e1, Int.mul_comm (pow2 (0 - p)) (pow2 (j + p)), Int.mul_left_comm] at hb
          exact hb
        · omega
      exact ⟨Int.ediv_nonneg hn (by omega), Int.ediv_lt_of_lt_mul hsd hlt⟩
    · cases hs
      have hq := pow2_pos p
      have hlt : n * pow2 p < pow2 (j + p) * d := by
        split at hb
        · have e1 : pow2 (j + p) = pow2 j * pow2 p := pow2_add' (by omega) (by omega)
          rw [e1, Int.mul_comm (pow2 j), Int.mul_assoc, Int.mul_comm (pow2 j)]
          rw [Int.mul_comm n]
          exact Int.mul_lt_mul_of_pos_left hb hq
        · have e1 : pow2 p = pow2 (-j) * pow2 (j + p) := by
            rw [← pow2_add' (by omega) hjp]; congr 1; omega
          rw [e1, ← Int.mul_assoc, Int.mul_comm (pow2 (j + p))]
          exact Int.mul_lt_mul_of_pos_right hb hP
      exact ⟨Int.ediv_nonneg (Int.mul_nonneg hn (by omega)) hd,
        Int.ediv_lt_of_lt_mul hd0 hlt⟩
  · have : d = 0 := by omega
    subst this
    unfold scaled at hs
    split at hs <;> cases hs <;> simp <;> omega

/-! ## Bit patterns -/

/-- A format of at least two exponent bits and two significand bits. -/
structure FPFormat (e s : Int) : Prop where
  he : 2 ≤ e
  hs : 2 ≤ s

theorem fpOk_of {e s x : Int} (h0 : 0 ≤ x) (h1 : x < pow2 (e + s))
    (hn : fp_nan e s x = true → x = fp_nan_bits e s) : FPOk e s x := by
  refine ⟨h0, h1, ?_⟩
  unfold fp_canonical
  split
  · exact hn ‹_›
  · rfl

theorem fp_bits_fields {e s : Int} (hF : FPFormat e s) {neg : Bool} {be f : Int}
    (hb0 : 0 ≤ be) (hb1 : be < pow2 e) (hf0 : 0 ≤ f) (hf1 : f < pow2 (s - 1)) :
    0 ≤ fp_bits e s neg be f ∧ fp_bits e s neg be f < pow2 (e + s) ∧
      fp_exp e s (fp_bits e s neg be f) = be ∧ fp_frac s (fp_bits e s neg be f) = f := by
  have hF1 := hF.he; have hF2 := hF.hs
  have hS := pow2_pos (s - 1)
  have hE := pow2_pos e
  have hES : pow2 (e + s - 1) = pow2 e * pow2 (s - 1) := by
    rw [← pow2_add' (by omega) (by omega)]; congr 1; omega
  have hES2 : pow2 (e + s) = 2 * (pow2 e * pow2 (s - 1)) := by
    rw [pow2_succ (by omega), hES]
  generalize hSv : pow2 (s - 1) = S at *
  generalize hEv : pow2 e = E at *
  have hc : ∃ c, (c = 0 ∨ c = E) ∧ fp_bits e s neg be f = f + (c + be) * S := by
    unfold fp_bits
    cases neg
    · exact ⟨0, .inl rfl, by simp [hSv]; omega⟩
    · refine ⟨E, .inr rfl, ?_⟩
      simp only [↓reduceDIte, hES, hSv, Int.add_mul]; omega
  obtain ⟨c, hc', hx⟩ := hc
  have hbS : be * S ≤ (E - 1) * S := Int.mul_le_mul_of_nonneg_right (by omega) (by omega)
  rw [Int.sub_mul, Int.one_mul] at hbS
  have hcS : c * S = 0 ∨ c * S = E * S := by rcases hc' with rfl | rfl <;> simp
  have hbe0 : 0 ≤ be * S := Int.mul_nonneg hb0 (by omega)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hx, Int.add_mul]; omega
  · rw [hx, Int.add_mul, hES2]; omega
  · unfold fp_exp
    rw [hx, hSv, hEv, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt hf0 hf1,
      Int.zero_add]
    rcases hc' with rfl | rfl
    · simp only [Int.zero_add]; exact Int.emod_eq_of_lt hb0 hb1
    · rw [Int.add_comm, ← Int.emod_eq_add_self_emod]; exact Int.emod_eq_of_lt hb0 hb1
  · unfold fp_frac
    rw [hx, hSv, Int.add_mul_emod_self_right]; exact Int.emod_eq_of_lt hf0 hf1

theorem fp_bits_ok {e s : Int} (hF : FPFormat e s) {neg : Bool} {be f : Int}
    (hb0 : 0 ≤ be) (hb1 : be < pow2 e) (hf0 : 0 ≤ f) (hf1 : f < pow2 (s - 1))
    (hnn : be ≠ fp_max_exp e ∨ f = 0) : FPOk e s (fp_bits e s neg be f) := by
  obtain ⟨h0, h1, hx, hf⟩ := fp_bits_fields hF (neg := neg) hb0 hb1 hf0 hf1
  refine fpOk_of h0 h1 fun hn => ?_
  unfold fp_nan at hn
  rw [hx, hf] at hn
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    at hn
  rcases hnn with h | h
  · exact absurd hn.1 h
  · exact absurd h hn.2

theorem fp_max_exp_lt {e : Int} : fp_max_exp e < pow2 e := by unfold fp_max_exp; omega

theorem fp_max_exp_ge {e : Int} (he : 2 ≤ e) : 3 ≤ fp_max_exp e := by
  unfold fp_max_exp
  have := pow2_mono (show 2 ≤ e from he)
  rw [pow2_succ (by omega : (0 : Int) < 2), pow2_succ (by omega : (0 : Int) < 2 - 1),
    pow2_le_one (by omega : (2 : Int) - 1 - 1 ≤ 0)] at this
  omega

theorem fp_nan_bits_ok {e s : Int} (hF : FPFormat e s) : FPOk e s (fp_nan_bits e s) := by
  have hs := hF.hs
  have h2 : pow2 (s - 1) = 2 * pow2 (s - 2) := by
    rw [pow2_succ (by omega)]; congr 2; omega
  have := pow2_pos (s - 2)
  obtain ⟨h0, h1, -, -⟩ := fp_bits_fields hF (neg := false) (be := fp_max_exp e)
    (f := pow2 (s - 2)) (by have := fp_max_exp_ge hF.he; omega) fp_max_exp_lt (by omega)
    (by omega)
  exact fpOk_of h0 h1 fun _ => rfl

theorem fp_zero_bits_ok {e s : Int} (hF : FPFormat e s) (neg : Bool) :
    FPOk e s (fp_zero_bits e s neg) :=
  fp_bits_ok hF (Int.le_refl 0) (pow2_pos e) (Int.le_refl 0) (pow2_pos _) (.inr rfl)

theorem fp_inf_bits_ok {e s : Int} (hF : FPFormat e s) (neg : Bool) :
    FPOk e s (fp_inf_bits e s neg) :=
  fp_bits_ok hF (by have := fp_max_exp_ge hF.he; omega) fp_max_exp_lt (Int.le_refl 0)
    (pow2_pos _) (.inr rfl)

theorem dite_ok {c : Prop} [Decidable c] {Q : Int → Prop} {a b : Int} (ha : Q a) (hb : Q b) :
    Q (if _h : c then a else b) := by
  by_cases h : c
  · rw [dif_pos h]; exact ha
  · rw [dif_neg h]; exact hb

theorem fp_overflow_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) (neg : Bool) :
    FPOk e s (fp_overflow rm e s neg) := by
  have := fp_max_exp_ge hF.he
  have := @fp_max_exp_lt e
  have := pow2_pos (s - 1)
  unfold fp_overflow
  exact dite_ok (fp_inf_bits_ok hF neg)
    (fp_bits_ok hF (by omega) (by omega) (by omega) (by omega) (.inl (by omega)))

theorem fp_pack_ok {e s : Int} (hF : FPFormat e s) {rm : RoundingMode} {neg : Bool}
    {qe m : Int} (hm0 : 0 ≤ m) (hm : m ≤ pow2 s) (hq : 1 ≤ qe + (s - 1) + fp_bias e) :
    FPOk e s (fp_pack rm e s neg qe m) := by
  have hs := hF.hs
  have hS2 : pow2 s = 2 * pow2 (s - 1) := pow2_succ (by omega)
  have hS := pow2_pos (s - 1)
  have hmx := fp_max_exp_ge hF.he
  have hml := @fp_max_exp_lt e
  unfold fp_pack
  dsimp only
  by_cases hc : m = pow2 s
  · simp only [hc, decide_true, ↓reduceDIte]
    rw [dif_neg (by omega), dif_neg (by omega)]
    by_cases ho : fp_max_exp e ≤ qe + 1 + (s - 1) + fp_bias e
    · rw [dif_pos ho]; exact fp_overflow_ok hF rm neg
    · rw [dif_neg ho]
      exact fp_bits_ok hF (by omega) (by omega) (by omega) (by omega) (.inl (by omega))
  · simp only [hc, decide_false, Bool.false_eq_true, ↓reduceDIte]
    by_cases h0 : m = 0
    · rw [dif_pos h0]; exact fp_zero_bits_ok hF neg
    rw [dif_neg h0]
    by_cases h1 : m < pow2 (s - 1)
    · rw [dif_pos h1]; exact fp_bits_ok hF (Int.le_refl 0) (pow2_pos e) hm0 h1 (.inl (by omega))
    rw [dif_neg h1]
    by_cases ho : fp_max_exp e ≤ qe + (s - 1) + fp_bias e
    · rw [dif_pos ho]; exact fp_overflow_ok hF rm neg
    · rw [dif_neg ho]
      exact fp_bits_ok hF (by omega) (by omega) (by omega) (by omega) (.inl (by omega))

theorem fp_round_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {n d : Int}
    (hd : 0 ≤ d) : FPOk e s (fp_round rm e s (.Rat n d)) := by
  have hs := hF.hs
  unfold fp_round
  dsimp only
  have hn : 0 ≤ abs n := by rw [abs_eq]; omega
  generalize hk : rat_ilog2 (.Rat (abs n) d) = k
  generalize hK : (if _h : k < 1 - fp_bias e then 1 - fp_bias e else k) = K
  have hkK : k ≤ K ∧ 1 - fp_bias e ≤ K := by subst hK; split <;> omega
  have hb : 0 < d → RatBelow (abs n) d (K + 1) := fun hd0 =>
    ratBelow_mono hn hd0 (hk ▸ ilog2_bound hn hd0) (by omega)
  obtain ⟨sn, sd, hsc⟩ : ∃ sn sd, scaled (abs n) d (0 - (K - (s - 1))) = .Rat sn sd := by
    cases scaled (abs n) d (0 - (K - (s - 1))); exact ⟨_, _, rfl⟩
  rw [hsc]
  dsimp only
  obtain ⟨hi0, hi1⟩ := scaled_bound hn hd hb (by omega) hsc
  rw [show K + 1 + (0 - (K - (s - 1))) = s by omega] at hi1
  refine fp_pack_ok hF ?_ ?_ (by omega)
  · split <;> omega
  · split <;> omega


theorem fp_round_ok' {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {q : Semantics.Rat}
    (h : ∃ n d, q = .Rat n d ∧ 0 ≤ d) : FPOk e s (fp_round rm e s q) := by
  obtain ⟨n, d, rfl, hd⟩ := h
  exact fp_round_ok hF rm hd

/-! ## Rationals of bit patterns -/

theorem dite_P {α : Sort _} {P : α → Prop} {c : Prop} [Decidable c] {a : c → α}
    {b : ¬c → α}
    (ha : ∀ h, P (a h)) (hb : ∀ h, P (b h)) : P (dite c a b) := by
  by_cases h : c
  · rw [dif_pos h]; exact ha h
  · rw [dif_neg h]; exact hb h

theorem fp_rat_den (e s x : Int) : ∃ n d, fp_rat e s x = .Rat n d ∧ 0 < d := by
  unfold fp_rat
  dsimp only
  exact dite_P (P := fun q => ∃ n d, q = Semantics.Rat.Rat n d ∧ 0 < d)
    (fun _ => ⟨_, _, rfl, pow2_pos _⟩) (fun _ => ⟨_, _, rfl, by decide⟩)

theorem fp_rat_num_nonneg {e s x : Int} (hsg : fp_sign e s x = false) :
    ∃ n d, fp_rat e s x = .Rat n d ∧ 0 < d ∧ 0 ≤ n := by
  have hS := pow2_pos (s - 1)
  have hf : 0 ≤ fp_frac s x := by unfold fp_frac; exact Int.emod_nonneg _ (by omega)
  have hm : 0 ≤ (if _h : fp_exp e s x = 0 then fp_frac s x else fp_frac s x + pow2 (s - 1)) :=
    dite_P (P := fun m => 0 ≤ m) (fun _ => hf) (fun _ => by omega)
  unfold fp_rat
  dsimp only
  simp only [hsg, Bool.false_eq_true, ↓reduceDIte, Int.one_mul]
  exact dite_P (P := fun q => ∃ n d, q = Semantics.Rat.Rat n d ∧ 0 < d ∧ 0 ≤ n)
    (fun _ => ⟨_, _, rfl, pow2_pos _, hm⟩)
    (fun _ => ⟨_, _, rfl, by decide, Int.mul_nonneg hm (Int.le_of_lt (pow2_pos _))⟩)

theorem rat_add_den {a b : Semantics.Rat} (ha : ∃ n d, a = .Rat n d ∧ 0 < d)
    (hb : ∃ n d, b = .Rat n d ∧ 0 < d) : ∃ n d, rat_add a b = .Rat n d ∧ 0 < d := by
  obtain ⟨n, d, rfl, hd⟩ := ha
  obtain ⟨m, k, rfl, hk⟩ := hb
  exact ⟨_, _, rfl, Int.mul_pos hd hk⟩

theorem rat_mul_den {a b : Semantics.Rat} (ha : ∃ n d, a = .Rat n d ∧ 0 < d)
    (hb : ∃ n d, b = .Rat n d ∧ 0 < d) : ∃ n d, rat_mul a b = .Rat n d ∧ 0 < d := by
  obtain ⟨n, d, rfl, hd⟩ := ha
  obtain ⟨m, k, rfl, hk⟩ := hb
  exact ⟨_, _, rfl, Int.mul_pos hd hk⟩

theorem rat_div_den {a b : Semantics.Rat} (ha : ∃ n d, a = .Rat n d ∧ 0 < d)
    (hb : ∃ n d, b = .Rat n d ∧ 0 < d) : ∃ n d, rat_div a b = .Rat n d ∧ 0 ≤ d := by
  obtain ⟨n, d, rfl, hd⟩ := ha
  obtain ⟨m, k, rfl, hk⟩ := hb
  unfold rat_div
  refine dite_P (P := fun q => ∃ n d, q = Semantics.Rat.Rat n d ∧ 0 ≤ d)
    (fun h => ?_) (fun h => ?_)
  · refine ⟨_, _, rfl, ?_⟩
    have : 0 < d * (0 - m) := Int.mul_pos hd (by omega)
    rw [Int.mul_sub, Int.mul_zero] at this; omega
  · exact ⟨_, _, rfl, Int.mul_nonneg (by omega) (by omega)⟩

theorem den_weak {q : Semantics.Rat} (h : ∃ n d, q = .Rat n d ∧ 0 < d) :
    ∃ n d, q = .Rat n d ∧ 0 ≤ d := by
  obtain ⟨n, d, rfl, hd⟩ := h
  exact ⟨n, d, rfl, by omega⟩

/-! ## The operations -/

theorem fpOk_canonical {e s x : Int} (h : FPOk e s x) : fp_canonical e s x = x := h.2.2.symm

/-- The canonical form of a bit pattern of the format's width is canonical. -/
theorem fp_canonical_ok {e s : Int} (hF : FPFormat e s) {x : Int} (h0 : 0 ≤ x)
    (h1 : x < pow2 (e + s)) : FPOk e s (fp_canonical e s x) := by
  unfold fp_canonical
  split
  · exact fp_nan_bits_ok hF
  · exact fpOk_of h0 h1 fun h => absurd h ‹_›

theorem fp_nan_shift {e s : Int} (hF : FPFormat e s) (x c : Int) :
    fp_nan e s (x + c * pow2 (e + s - 1)) = fp_nan e s x := by
  have hES : pow2 (e + s - 1) = pow2 e * pow2 (s - 1) := by
    rw [← pow2_add' (by have := hF.he; omega) (by have := hF.hs; omega)]; congr 1; omega
  have hS := pow2_pos (s - 1)
  unfold fp_nan fp_exp fp_frac
  rw [hES, ← Int.mul_assoc, Int.add_mul_emod_self_right, Int.add_mul_ediv_right _ _ (by omega),
    Int.add_mul_emod_self_right]

theorem fp_neg_ok {e s : Int} (hF : FPFormat e s) {x : Int} (h : FPOk e s x) :
    FPOk e s (fp_neg e s x) := by
  obtain ⟨h0, h1, h2⟩ := h
  have hT : pow2 (e + s) = 2 * pow2 (e + s - 1) :=
    pow2_succ (by have := hF.he; have := hF.hs; omega)
  unfold fp_neg
  by_cases hn : fp_nan e s x = true
  · rw [dif_pos hn]; exact fp_nan_bits_ok hF
  rw [dif_neg hn]
  by_cases hsg : fp_sign e s x = true
  · rw [dif_pos hsg]
    unfold fp_sign at hsg
    simp only [decide_eq_true_eq] at hsg
    refine fpOk_of (by omega) (by omega) fun hn' => ?_
    rw [show x - pow2 (e + s - 1) = x + (-1) * pow2 (e + s - 1) by omega, fp_nan_shift hF] at hn'
    exact absurd hn' hn
  · rw [dif_neg hsg]
    unfold fp_sign at hsg
    simp only [decide_eq_true_eq] at hsg
    refine fpOk_of (by omega) (by omega) fun hn' => ?_
    rw [show x + pow2 (e + s - 1) = x + 1 * pow2 (e + s - 1) by omega, fp_nan_shift hF] at hn'
    exact absurd hn' hn

theorem fp_abs_ok {e s : Int} (hF : FPFormat e s) {x : Int} (h : FPOk e s x) :
    FPOk e s (fp_abs e s x) := by
  unfold fp_abs
  exact dite_ok (fp_neg_ok hF h) (by rw [fpOk_canonical h]; exact h)

theorem fp_add_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x y : Int}
    (hx : FPOk e s x) (hy : FPOk e s y) : FPOk e s (fp_add rm e s x y) := by
  unfold fp_add
  refine dite_ok (fp_nan_bits_ok hF) (dite_ok (dite_ok (fp_nan_bits_ok hF) hx) (dite_ok hy ?_))
  exact dite_ok (dite_ok hx (fp_zero_bits_ok hF _))
    (fp_round_ok' hF rm (den_weak (rat_add_den (fp_rat_den e s x) (fp_rat_den e s y))))

theorem fp_mul_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x y : Int} :
    FPOk e s (fp_mul rm e s x y) := by
  unfold fp_mul
  exact dite_ok (fp_nan_bits_ok hF) (dite_ok (dite_ok (fp_nan_bits_ok hF) (fp_inf_bits_ok hF _))
    (dite_ok (fp_zero_bits_ok hF _)
      (fp_round_ok' hF rm (den_weak (rat_mul_den (fp_rat_den e s x) (fp_rat_den e s y))))))

theorem fp_div_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x y : Int} :
    FPOk e s (fp_div rm e s x y) := by
  unfold fp_div
  exact dite_ok (fp_nan_bits_ok hF) (dite_ok (fp_inf_bits_ok hF _) (dite_ok (fp_zero_bits_ok hF _)
    (dite_ok (fp_inf_bits_ok hF _) (dite_ok (fp_zero_bits_ok hF _)
      (fp_round_ok' hF rm (rat_div_den (fp_rat_den e s x) (fp_rat_den e s y)))))))

theorem fp_max_ok {e s : Int} {x y : Int} (b : Bool) (hx : FPOk e s x) (hy : FPOk e s y) :
    FPOk e s (fp_max e s x y b) := by
  unfold fp_max
  exact dite_ok (by rw [fpOk_canonical hy]; exact hy) (dite_ok hx (dite_ok (dite_ok hy hx)
    (dite_ok hy hx)))

theorem fp_op_ok {e s : Int} (hF : FPFormat e s) (op : FPOp) (rm : RoundingMode) {x y : Int}
    (hx : FPOk e s x) (hy : FPOk e s y) : FPOk e s (fp_op op rm e s x y) := by
  cases op
  · exact fp_add_ok hF rm hx hy
  · exact fp_add_ok hF rm hx (fp_neg_ok hF hy)
  · exact fp_mul_ok hF rm
  · exact fp_div_ok hF rm
  · exact fp_max_ok false hx hy
  · exact fp_max_ok true hx hy

theorem fp_fma_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x y z : Int}
    (hz : FPOk e s z) : FPOk e s (fp_fma rm e s x y z) := by
  unfold fp_fma
  exact dite_ok (fp_nan_bits_ok hF) (dite_ok (dite_ok (fp_nan_bits_ok hF) (fp_inf_bits_ok hF _))
    (dite_ok hz (dite_ok (dite_ok hz (fp_zero_bits_ok hF _))
      (fp_round_ok' hF rm (den_weak (rat_add_den
        (rat_mul_den (fp_rat_den e s x) (fp_rat_den e s y)) (fp_rat_den e s z)))))))

theorem fp_round_integral_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x : Int}
    (hx : FPOk e s x) : FPOk e s (fp_round_integral rm e s x) := by
  unfold fp_round_integral
  exact dite_ok (by rw [fpOk_canonical hx]; exact hx)
    (dite_ok (fp_zero_bits_ok hF _) (fp_round_ok hF rm (by omega)))

theorem fp_of_rat_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {n d : Int}
    (hd : 0 ≤ d) : FPOk e s (fp_of_rat rm e s (.Rat n d)) := by
  unfold fp_of_rat
  exact dite_ok (fp_zero_bits_ok hF _) (fp_round_ok hF rm hd)


/-! ## Square roots -/

theorem isqrt_from_bound (n : Int) (hn : 0 < n) (x : Int) (hx : 0 < x) :
    0 ≤ isqrt_from n x ∧ (isqrt_from n x * isqrt_from n x ≤ n ∨ isqrt_from n x ≤ 1) := by
  rw [isqrt_from]
  by_cases h : 0 < (x + n / x) / 2 ∧ (x + n / x) / 2 < x
  · rw [dif_pos h]; exact isqrt_from_bound n hn _ h.1
  · rw [dif_neg h]
    have hq : 0 ≤ n / x := Int.ediv_nonneg (by omega) (by omega)
    refine ⟨by omega, ?_⟩
    by_cases h1 : x ≤ 1
    · exact Or.inr h1
    · left
      have hxq : x ≤ n / x := by omega
      have := Int.ediv_mul_le n (show x ≠ 0 by omega)
      have := Int.mul_le_mul_of_nonneg_right hxq (show 0 ≤ x by omega)
      omega
termination_by x.toNat
decreasing_by omega

theorem isqrt_bound {m P : Int} (hP : 1 < P) (hm : m < P * P) : 0 ≤ isqrt m ∧ isqrt m < P := by
  unfold isqrt
  by_cases h : m ≤ 0
  · rw [dif_pos h]; omega
  · rw [dif_neg h]
    obtain ⟨h0, h1⟩ := isqrt_from_bound m (by omega) _ (pow2_pos _)
    refine ⟨h0, ?_⟩
    rcases h1 with h1 | h1
    · by_cases hc : P ≤ isqrt_from m (pow2 ((bitlen m + 1) / 2))
      · have := Int.mul_le_mul hc hc (by omega) (by omega)
        omega
      · omega
    · omega

theorem fp_sqrt_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {x : Int}
    (hx : FPOk e s x) : FPOk e s (fp_sqrt rm e s x) := by
  have hs := hF.hs
  unfold fp_sqrt
  refine dite_ok (fp_nan_bits_ok hF) (dite_ok hx ?_)
  by_cases hsg : fp_sign e s x = true
  · rw [dif_pos hsg]; exact fp_nan_bits_ok hF
  rw [dif_neg hsg]
  refine dite_ok hx ?_
  obtain ⟨n, d, hq, hd, hn⟩ := fp_rat_num_nonneg (e := e) (s := s) (x := x) (by simpa using hsg)
  rw [hq]
  dsimp only
  generalize hk : rat_ilog2 (.Rat n d) = k
  generalize hK : (if _h : k / 2 < 1 - fp_bias e then 1 - fp_bias e else k / 2) = K
  have hkK : k / 2 ≤ K ∧ 1 - fp_bias e ≤ K := by subst hK; split <;> omega
  have hb : 0 < d → RatBelow n d (2 * s + 2 * (K - (s - 1))) := fun hd0 =>
    ratBelow_mono hn hd0 (hk ▸ ilog2_bound hn hd0) (by omega)
  obtain ⟨sn, sd, hsc⟩ : ∃ sn sd, scaled n d (2 - 2 * (K - (s - 1))) = .Rat sn sd := by
    cases scaled n d (2 - 2 * (K - (s - 1))); exact ⟨_, _, rfl⟩
  rw [hsc]
  dsimp only
  obtain ⟨hi0, hi1⟩ := scaled_bound hn (by omega) hb (by omega) hsc
  rw [show 2 * s + 2 * (K - (s - 1)) + (2 - 2 * (K - (s - 1))) = (s + 1) + (s + 1) by omega,
    pow2_add' (by omega) (by omega)] at hi1
  have hP : pow2 (s + 1) = 2 * pow2 s := by
    rw [pow2_succ (by omega)]; congr 2; omega
  have hS := pow2_pos s
  obtain ⟨ht0, ht1⟩ := isqrt_bound (by omega) hi1
  refine fp_pack_ok hF ?_ ?_ (by omega)
  · exact dite_P (P := fun c => 0 ≤ isqrt (sn / sd) / 2 + c) (fun _ => by omega)
      (fun _ => by omega)
  · exact dite_P (P := fun c => isqrt (sn / sd) / 2 + c ≤ pow2 s) (fun _ => by omega)
      (fun _ => by omega)


/-! ## Casts -/

theorem fp_cast_fp_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) (e2 s2 x : Int) :
    ∃ y, fp_cast rm e s (.FPV e2 s2 x) = .Ok y ∧ FPOk e s y := by
  unfold fp_cast
  refine dite_P (P := fun r => ∃ y, r = Result.Ok y ∧ FPOk e s y)
    (fun _ => ⟨_, rfl, fp_nan_bits_ok hF⟩)
    fun _ => dite_P (P := fun r => ∃ y, r = Result.Ok y ∧ FPOk e s y)
      (fun _ => ⟨_, rfl, fp_inf_bits_ok hF _⟩) fun _ =>
      dite_P (P := fun r => ∃ y, r = Result.Ok y ∧ FPOk e s y)
        (fun _ => ⟨_, rfl, fp_zero_bits_ok hF _⟩)
        fun _ => ⟨_, rfl, fp_round_ok' hF rm (den_weak (fp_rat_den e2 s2 x))⟩

theorem fp_cast_bv_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) (sg : Bool) (w x : Int) :
    ∃ y, fp_cast rm e s (.BVV sg w x) = .Ok y ∧ FPOk e s y :=
  ⟨_, rfl, fp_of_rat_ok hF rm (by decide)⟩

theorem fp_cast_real_ok {e s : Int} (hF : FPFormat e s) (rm : RoundingMode) {n d : Int}
    (hd : 0 < d) : ∃ y, fp_cast rm e s (.RealV n d) = .Ok y ∧ FPOk e s y :=
  ⟨_, rfl, fp_of_rat_ok hF rm (by omega)⟩

/-! ## The rules -/

section
variable {O : Oracle} {P : Program}

theorem hasType_rm {env : Env} {v : Value} (h : HasType O P env v .RoundingModeType) :
    ∃ m, v = .RoundingModeV m := by
  have := (Prim.hasType_iff Prim.rounding).mp h
  cases v <;> simp [prim_has_type] at this ⊢

theorem strict_fpRound : BinStrict O P .FPRound (fun _ r v => match r, v with
    | .RoundingModeV m, .FPV e s x => .Ok (.FPV e s (fp_round_integral m e s x))
    | _, _ => .Stuck) := by
  intro _ _ _ _ r v ha hb
  rw [eval]; simp only [eval_rm, ha, hb]
  cases r <;> (try rfl) <;> cases v <;> rfl

theorem strict_fpSqrt : BinStrict O P .Sqrt (fun _ r v => match r, v with
    | .RoundingModeV m, .FPV e s x => .Ok (.FPV e s (fp_sqrt m e s x))
    | _, _ => .Stuck) := by
  intro _ _ _ _ r v ha hb
  rw [eval]; simp only [eval_rm, ha, hb]
  cases r <;> (try rfl) <;> cases v <;> rfl

theorem strict_fpCast (e s : Int) : BinStrict O P (.FPCast e s) (fun _ r v => match r with
    | .RoundingModeV m => (match fp_cast m e s v with
      | .Ok x => .Ok (.FPV e s x) | .Stuck => .Stuck | .OutOfFuel => .OutOfFuel)
    | _ => .Stuck) := by
  intro _ _ _ _ r v ha hb
  rw [eval]; simp only [eval_rm, ha, hb]
  cases r <;> rfl

theorem strict_fpFromBinary (e s : Int) : UnStrict O P (.FPFromBinary e s) (fun _ v => match v with
    | .BVV _ w x => if _h : w = e + s then .Ok (.FPV e s (fp_canonical e s x)) else .Stuck
    | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; cases v <;> rfl

theorem strict_fpToReal : UnStrict O P .FPToReal (fun _ v => match v with
    | .FPV e s x => if _h : fp_nan e s x = true ∨ fp_inf e s x = true then .Stuck else
      (match fp_rat e s x with | .Rat n d => real n d)
    | _ => .Stuck) := by
  intro _ _ _ v ha; rw [eval, ha]; cases v <;> rfl

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}

theorem Typed.fpAdd (hO : O.Sound) {r a b : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPAdd r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPAddOp _ fun _ _ _ _ _ => by rw [eval]; try rfl)
    (fun m _ _ hx hy => fp_op_ok hF .FPAddOp m hx hy) hr ha hb

theorem Typed.fpSub (hO : O.Sound) {r a b : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPSub r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPSubOp _ fun _ _ _ _ _ => by rw [eval]; try rfl)
    (fun m _ _ hx hy => fp_op_ok hF .FPSubOp m hx hy) hr ha hb

theorem Typed.fpMul (hO : O.Sound) {r a b : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPMul r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPMulOp _ fun _ _ _ _ _ => by rw [eval]; try rfl)
    (fun m _ _ hx hy => fp_op_ok hF .FPMulOp m hx hy) hr ha hb

theorem Typed.fpDiv (hO : O.Sound) {r a b : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) : Typed O P S C Φ Γ (.FPDiv r a b) (.FPType e s) :=
  .fpArith hO (strict_fpBinary .FPDivOp _ fun _ _ _ _ _ => by rw [eval]; try rfl)
    (fun m _ _ hx hy => fp_op_ok hF .FPDivOp m hx hy) hr ha hb

theorem Typed.fpMax (hO : O.Sound) {a b : Expr} {e s : Int} (hF : FPFormat e s)
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPMax a b) (.FPType e s) :=
  .fpMinMax hO (strict_fpMinMax .FPMaxOp _ fun _ _ _ _ => by rw [eval]; try rfl)
    (fun _ _ hx hy => fp_op_ok hF .FPMaxOp .RNE hx hy) ha hb

theorem Typed.fpMin (hO : O.Sound) {a b : Expr} {e s : Int} (hF : FPFormat e s)
    (ha : Typed O P S C Φ Γ a (.FPType e s)) (hb : Typed O P S C Φ Γ b (.FPType e s)) :
    Typed O P S C Φ Γ (.FPMin a b) (.FPType e s) :=
  .fpMinMax hO (strict_fpMinMax .FPMinOp _ fun _ _ _ _ => by rw [eval]; try rfl)
    (fun _ _ hx hy => fp_op_ok hF .FPMinOp .RNE hx hy) ha hb

theorem Typed.fpNeg (hO : O.Sound) {a : Expr} {e s : Int} (hF : FPFormat e s)
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPUMinus a) (.FPType e s) :=
  .un hO strict_fpNeg ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, fp_neg_ok hF hx⟩⟩

theorem Typed.fpAbs (hO : O.Sound) {a : Expr} {e s : Int} (hF : FPFormat e s)
    (ha : Typed O P S C Φ Γ a (.FPType e s)) : Typed O P S C Φ Γ (.FPAbs a) (.FPType e s) :=
  .un hO strict_fpAbs ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, fp_abs_ok hF hx⟩⟩

/-- The rounding of a number to an integral number of its format. -/
theorem Typed.fpRound (hO : O.Sound) {r a : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.FPRound r a) (.FPType e s) :=
  .bin hO strict_fpRound hr ha fun _ _ _ u v _ _ hu hv => by
    obtain ⟨m, rfl⟩ := hasType_rm hu
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, fp_round_integral_ok hF m hx⟩⟩

theorem Typed.fpSqrt (hO : O.Sound) {r a : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s)) :
    Typed O P S C Φ Γ (.Sqrt r a) (.FPType e s) :=
  .bin hO strict_fpSqrt hr ha fun _ _ _ u v _ _ hu hv => by
    obtain ⟨m, rfl⟩ := hasType_rm hu
    obtain ⟨x, rfl, hx⟩ := hasType_fp.mp hv
    exact ⟨_, Eventually.pure rfl, hasType_fp.mpr ⟨_, rfl, fp_sqrt_ok hF m hx⟩⟩

/-- A cast to a format, of a number of a format, a bit-vector or a real (`hA`). -/
theorem Typed.fpCast (hO : O.Sound) {r a : Expr} {A : Ty} {e s : Int} (hF : FPFormat e s)
    (hA : (∃ e2 s2, A = .FPType e2 s2) ∨ (∃ sg w, A = .BVType sg w) ∨ A = .RealType)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a A) :
    Typed O P S C Φ Γ (.FPCast e s r a) (.FPType e s) :=
  .bin hO (strict_fpCast e s) hr ha fun _ _ _ u v _ _ hu hv => by
    obtain ⟨m, rfl⟩ := hasType_rm hu
    obtain ⟨y, hy, hok⟩ : ∃ y, fp_cast m e s v = .Ok y ∧ FPOk e s y := by
      rcases hA with ⟨e2, s2, rfl⟩ | ⟨sg, w, rfl⟩ | rfl
      · obtain ⟨x, rfl, -⟩ := hasType_fp.mp hv; exact fp_cast_fp_ok hF m e2 s2 x
      · obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv; exact fp_cast_bv_ok hF m sg w x
      · obtain ⟨n, d, rfl, hd, -⟩ := hasType_real.mp hv; exact fp_cast_real_ok hF m hd
    exact ⟨_, Eventually.pure (by simp only [hy]), hasType_fp.mpr ⟨_, rfl, hok⟩⟩

/-- The number of a format with the bit pattern of a bit-vector of its width. -/
theorem Typed.fpFromBinary (hO : O.Sound) {a : Expr} {sg : Bool} {e s : Int} (hF : FPFormat e s)
    (ha : Typed O P S C Φ Γ a (.BVType sg (e + s))) :
    Typed O P S C Φ Γ (.FPFromBinary e s a) (.FPType e s) :=
  .un hO (strict_fpFromBinary e s) ha fun _ _ _ _ _ hv => by
    obtain ⟨x, rfl, h0, h1⟩ := hasType_bv.mp hv
    exact ⟨_, Eventually.pure (by simp only [↓reduceDIte]),
      hasType_fp.mpr ⟨_, rfl, fp_canonical_ok hF h0 h1⟩⟩

/-- The real of a number that is neither a NaN nor an infinity where `Φ` holds. -/
theorem Typed.fpToReal (hO : O.Sound) {a : Expr} {e s : Int}
    (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hfin : ∀ env, Sat O P Γ env → Φ env → ∀ x, Evals O P env a (.FPV e s x) →
      fp_nan e s x = false ∧ fp_inf e s x = false) :
    Typed O P S C Φ Γ (.FPToReal a) .RealType :=
  .un hO strict_fpToReal ha fun env hs hφ _ he hv => by
    obtain ⟨x, rfl, -⟩ := hasType_fp.mp hv
    obtain ⟨h1, h2⟩ := hfin env hs hφ x he
    obtain ⟨n, d, hq, hd⟩ := fp_rat_den e s x
    obtain ⟨n', d', hr, -, -⟩ := real_ok (n := n) (show d ≠ 0 by omega)
    refine ⟨_, Eventually.pure (g := (fun _ v => match v with
      | Value.FPV e s x => if _h : fp_nan e s x = true ∨ fp_inf e s x = true then .Stuck else
        (match fp_rat e s x with | .Rat n d => real n d)
      | _ => .Stuck) 0 (Value.FPV e s x)) ?_, hasType_realV (show d ≠ 0 by omega) hr⟩
    simp only [h1, h2, Bool.false_eq_true, or_self, ↓reduceDIte, hq, hr]

/-- The fused multiplication and addition of numbers of one format. -/
theorem Typed.fpFMA (hO : O.Sound) {r a b c : Expr} {e s : Int} (hF : FPFormat e s)
    (hr : Typed O P S C Φ Γ r .RoundingModeType) (ha : Typed O P S C Φ Γ a (.FPType e s))
    (hb : Typed O P S C Φ Γ b (.FPType e s)) (hc : Typed O P S C Φ Γ c (.FPType e s)) :
    Typed O P S C Φ Γ (.FPFMA r a b c) (.FPType e s) :=
  .op (args := [r, a, b, c]) (As := [.RoundingModeType, .FPType e s, .FPType e s, .FPType e s])
    rfl (by
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.mem_singleton,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    rintro _ _ (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact hr
    · exact ha
    · exact hb
    · exact hc) fun env _ _ vs hvs hts => by
    obtain ⟨t, vs1, rfl, ⟨n1, h1⟩, hvs1⟩ := evalsList_cons_inv hvs
    obtain ⟨u, vs2, rfl, ⟨n2, h2⟩, hvs2⟩ := evalsList_cons_inv hvs1
    obtain ⟨v, vs3, rfl, ⟨n3, h3⟩, hvs3⟩ := evalsList_cons_inv hvs2
    obtain ⟨w, vs4, rfl, ⟨n4, h4⟩, -⟩ := evalsList_cons_inv hvs3
    cases hts with
    | cons hT hts =>
      cases hts with
      | cons hU hts =>
        cases hts with
        | cons hV hts =>
          cases hts with
          | cons hW _ =>
            obtain ⟨m, rfl⟩ := hasType_rm hT
            obtain ⟨x, rfl, -⟩ := hasType_fp.mp hU
            obtain ⟨y, rfl, -⟩ := hasType_fp.mp hV
            obtain ⟨z, rfl, hz⟩ := hasType_fp.mp hW
            refine ⟨_, ⟨Max.max (Max.max n1 n2) (Max.max n3 n4), ?_⟩,
              hasType_fp.mpr ⟨_, rfl, fp_fma_ok (x := x) (y := y) hF m hz⟩⟩
            have hN : ∀ k, k = Max.max (Max.max n1 n2) (Max.max n3 n4) →
                eval O.lowA P true k env (.FPFMA r a b c) = .Ok (.FPV e s (fp_fma m e s x y z)) := by
              intro k hk
              rw [eval]
              simp only [eval_rm, eval_mono hO (show n1 ≤ k by omega) h1,
                eval_mono hO (show n2 ≤ k by omega) h2, eval_mono hO (show n3 ≤ k by omega) h3,
                eval_mono hO (show n4 ≤ k by omega) h4, and_self, ↓reduceDIte]
            exact hN _ rfl

end

end Stainless.Typing
