/- Copyright 2009-2026 EPFL, Lausanne -/
import Stainless.Typing.Primitives

/-!
# Arithmetic and comparisons in the judgment

The type checker's rules for the arithmetic operations (`+`, `-`, `*`, `/`, `%`, `mod` and the
negation) on the numeric types (integers, reals and bit-vectors, `Num`), and for the
comparisons (`<`, `>`, `<=`, `>=`) on the comparable types (`Comparable`: the numeric types and
characters). A division, and on integers a remainder or modulo, is typed where its divisor isn't
zero (a verification condition); bit-vectors define them by zero.

The operations on reals normalize their fractions (`real`), whose values have the real type
(`real_ok`, by the properties of `gcd`).
-/

namespace Stainless.Typing
open Stainless.Semantics

theorem gcd_natCast : ∀ (k m : Nat), gcd (m : Int) (k : Int) = (Nat.gcd m k : Int)
  | k, m => by
    rw [gcd]
    by_cases hk : (k : Int) = 0
    · have : k = 0 := by omega
      subst this; simp
    · rw [dite_eq_right_of_eq_false (eq_false hk), ← Int.natCast_emod, gcd_natCast (m % k) k]
      rw [Nat.gcd_comm k, ← Nat.gcd_rec, Nat.gcd_comm]
termination_by k => k
decreasing_by exact Nat.mod_lt _ (by omega)

theorem abs_eq (n : Int) : abs n = (n.natAbs : Int) := by
  rw [abs]; split <;> omega

theorem real_ok {n d : Int} (hd : d ≠ 0) :
    ∃ n' d', real n d = .Ok (.RealV n' d') ∧ 0 < d' ∧ gcd (abs n') d' = 1 := by
  rw [real, dite_eq_right_of_eq_false (eq_false hd)]
  simp only [abs_eq, gcd_natCast]
  have hG : 0 < Nat.gcd n.natAbs d.natAbs := Nat.gcd_pos_of_pos_right _ (by omega)
  have hcop := Nat.coprime_div_gcd_div_gcd hG
  have hgn : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ n :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _)
  have hgd : ((Nat.gcd n.natAbs d.natAbs : Nat) : Int) ∣ d :=
    Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_right _ _)
  generalize Nat.gcd n.natAbs d.natAbs = G at *
  obtain ⟨p, rfl⟩ := hgn
  obtain ⟨q, rfl⟩ := hgd
  have hG' : (G : Int) ≠ 0 := by omega
  rw [Int.mul_ediv_cancel_left _ hG', Int.mul_ediv_cancel_left _ hG']
  rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_div_cancel_left _ hG,
    Nat.mul_div_cancel_left _ hG] at hcop
  refine ⟨_, _, rfl, ?_, ?_⟩
  · split
    · have : q < 0 := by
        rcases Int.lt_or_lt_of_ne (show q ≠ 0 by rintro rfl; simp at hd) with h | h
        · exact h
        · have := Int.mul_pos (show (0:Int) < G by omega) h; omega
      omega
    · have : 0 < q := by
        rcases Int.lt_or_lt_of_ne (show q ≠ 0 by rintro rfl; simp at hd) with h | h
        · have := Int.mul_neg_of_pos_of_neg (show (0:Int) < G by omega) h; omega
        · exact h
      omega
  · split
    · have : q < 0 := by
        rcases Int.lt_or_lt_of_ne (show q ≠ 0 by rintro rfl; simp at hd) with h | h
        · exact h
        · have := Int.mul_pos (show (0:Int) < G by omega) h; omega
      have e : (0 - 1) * q = (q.natAbs : Int) := by omega
      have e' : ((0 - 1) * p).natAbs = p.natAbs := by
        rw [Int.natAbs_mul]; simp
      rw [e, e', gcd_natCast, hcop]; rfl
    · have : 0 < q := by
        rcases Int.lt_or_lt_of_ne (show q ≠ 0 by rintro rfl; simp at hd) with h | h
        · have := Int.mul_neg_of_pos_of_neg (show (0:Int) < G by omega) h; omega
        · exact h
      have e : 1 * q = (q.natAbs : Int) := by omega
      have e' : (1 * p).natAbs = p.natAbs := by simp
      rw [e, e', gcd_natCast, hcop]; rfl

theorem pow2_pos_nat : ∀ (k : Nat) (n : Int), n.toNat = k → 0 < pow2 n
  | 0, n, h => by rw [pow2, dif_pos (by omega)]; omega
  | k + 1, n, h => by
    rw [pow2, dif_neg (by omega)]
    have := pow2_pos_nat k (n - 1) (by omega)
    omega

theorem pow2_pos (n : Int) : 0 < pow2 n := pow2_pos_nat _ n rfl

/-- The numeric types. -/
inductive Num : Ty → Prop
  | int : Num .IntegerType
  | real : Num .RealType
  | bv {s w} : Num (.BVType s w)

/-- The types of integers and bit-vectors. -/
inductive IntLike : Ty → Prop
  | int : IntLike .IntegerType
  | bv {s w} : IntLike (.BVType s w)

/-- The types that the comparisons order. -/
inductive Comparable : Ty → Prop
  | num {A} : Num A → Comparable A
  | char : Comparable .CharType

/-- The divisor of a division isn't zero, as an integer or as a real. -/
def NonZero : Value → Prop
  | .IntV x => x ≠ 0
  | .RealV n _ => n ≠ 0
  | _ => True

/-- The boolean of a comparison as a value. -/
def boolR : Result Bool → Result Value
  | .Ok b => .Ok (.BoolV b)
  | .Stuck => .Stuck
  | .OutOfFuel => .OutOfFuel

section
variable {O : Oracle} {P : Program}

theorem hasType_real {env : Env} {v : Value} :
    HasType O P env v .RealType ↔ ∃ n d, v = .RealV n d ∧ 0 < d ∧ gcd (abs n) d = 1 := by
  rw [Prim.real.hasType_iff]
  cases v <;> simp [prim_has_type]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩
  · rintro ⟨_, _, ⟨rfl, rfl⟩, h1, h2⟩; exact ⟨h1, h2⟩

theorem hasType_bv {env : Env} {v : Value} {s : Bool} {w : Int} :
    HasType O P env v (.BVType s w) ↔ ∃ x, v = .BVV s w x ∧ 0 ≤ x ∧ x < pow2 w := by
  rw [Prim.bv.hasType_iff]
  cases v <;> simp [prim_has_type]
  constructor
  · rintro ⟨⟨rfl, rfl⟩, h1, h2⟩; exact ⟨_, ⟨rfl, rfl, rfl⟩, h1, h2⟩
  · rintro ⟨_, ⟨rfl, rfl, rfl⟩, h1, h2⟩; exact ⟨⟨rfl, rfl⟩, h1, h2⟩

theorem hasType_char {env : Env} {v : Value} :
    HasType O P env v .CharType ↔ ∃ c, v = .CharV c ∧ 0 ≤ c ∧ c < 65536 := by
  rw [Prim.char.hasType_iff]
  cases v <;> simp [prim_has_type]

theorem hasType_string {env : Env} {v : Value} :
    HasType O P env v .StringType ↔ ∃ cs, v = .StringV cs ∧ valid_chars cs = true := by
  rw [Prim.string.hasType_iff]
  cases v <;> simp [prim_has_type]

theorem hasType_bvV {env : Env} {s : Bool} {w x : Int} :
    HasType O P env (bv s w x) (.BVType s w) :=
  hasType_bv.mpr ⟨_, rfl, Int.emod_nonneg _ (by have := pow2_pos w; omega),
    Int.emod_lt_of_pos _ (pow2_pos w)⟩

theorem hasType_realV {env : Env} {n d : Int} {r : Value} (hd : d ≠ 0) (h : real n d = .Ok r) :
    HasType O P env r .RealType := by
  obtain ⟨n', d', h', hd', hg⟩ := real_ok (n := n) hd
  rw [h] at h'
  cases h'
  exact hasType_real.mpr ⟨_, _, rfl, hd', hg⟩

/-- The sum, difference and product of numbers are numbers of their type. -/
theorem arith_ok {A : Ty} (hA : Num A) {env : Env} {v w : Value} (hv : HasType O P env v A)
    (hw : HasType O P env w A) :
    (∃ r, arith_plus v w = .Ok r ∧ HasType O P env r A) ∧
      (∃ r, arith_minus v w = .Ok r ∧ HasType O P env r A) ∧
      (∃ r, arith_times v w = .Ok r ∧ HasType O P env r A) := by
  cases hA with
  | int =>
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    obtain ⟨j, rfl⟩ := hasType_int.mp hw
    exact ⟨⟨_, rfl, hasType_int.mpr ⟨_, rfl⟩⟩, ⟨_, rfl, hasType_int.mpr ⟨_, rfl⟩⟩,
      ⟨_, rfl, hasType_int.mpr ⟨_, rfl⟩⟩⟩
  | real =>
    obtain ⟨n, d, rfl, hd, -⟩ := hasType_real.mp hv
    obtain ⟨m, e, rfl, he, -⟩ := hasType_real.mp hw
    have hde : d * e ≠ 0 := by have := Int.mul_pos hd he; omega
    obtain ⟨_, _, h1, -⟩ := real_ok (n := n * e + m * d) hde
    obtain ⟨_, _, h2, -⟩ := real_ok (n := n * e - m * d) hde
    obtain ⟨_, _, h3, -⟩ := real_ok (n := n * m) hde
    exact ⟨⟨_, h1, hasType_realV hde h1⟩, ⟨_, h2, hasType_realV hde h2⟩,
      ⟨_, h3, hasType_realV hde h3⟩⟩
  | bv =>
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    obtain ⟨y, rfl, -⟩ := hasType_bv.mp hw
    simp only [arith_plus, arith_minus, arith_times, same_bv, decide_true, Bool.and_self,
      ↓reduceDIte]
    exact ⟨⟨_, rfl, hasType_bvV⟩, ⟨_, rfl, hasType_bvV⟩, ⟨_, rfl, hasType_bvV⟩⟩

/-- The negation of a number is a number of its type. -/
theorem arith_neg_ok {A : Ty} (hA : Num A) {env : Env} {v : Value} (hv : HasType O P env v A) :
    ∃ r, arith_neg v = .Ok r ∧ HasType O P env r A := by
  cases hA with
  | int =>
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    exact ⟨_, rfl, hasType_int.mpr ⟨_, rfl⟩⟩
  | real =>
    obtain ⟨n, d, rfl, hd, hg⟩ := hasType_real.mp hv
    refine ⟨_, rfl, hasType_real.mpr ⟨_, _, rfl, hd, ?_⟩⟩
    rw [abs_eq] at hg ⊢
    rwa [show (0 - n).natAbs = n.natAbs by omega]
  | bv =>
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    exact ⟨_, rfl, hasType_bvV⟩

/-- The quotient of numbers by a divisor that isn't zero is a number of their type. -/
theorem arith_div_ok {A : Ty} (hA : Num A) {env : Env} {v w : Value} (hv : HasType O P env v A)
    (hw : HasType O P env w A) (hz : NonZero w) :
    ∃ r, arith_div v w = .Ok r ∧ HasType O P env r A := by
  cases hA with
  | int =>
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    obtain ⟨j, rfl⟩ := hasType_int.mp hw
    simp only [NonZero] at hz
    exact ⟨_, by simp [arith_div, hz]; rfl, hasType_int.mpr ⟨_, rfl⟩⟩
  | real =>
    obtain ⟨n, d, rfl, hd, -⟩ := hasType_real.mp hv
    obtain ⟨m, e, rfl, he, -⟩ := hasType_real.mp hw
    simp only [NonZero] at hz
    have hdm : d * m ≠ 0 := by
      intro h
      rcases Int.mul_eq_zero.mp h with h | h <;> omega
    obtain ⟨_, _, h1, -⟩ := real_ok (n := n * e) hdm
    refine ⟨_, ?_, hasType_realV hdm h1⟩
    simp only [arith_div, hz, ↓reduceDIte]
    exact h1
  | bv =>
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    obtain ⟨y, rfl, -⟩ := hasType_bv.mp hw
    simp only [arith_div, same_bv, decide_true, Bool.and_self, ↓reduceDIte]
    split
    · split
      · exact ⟨_, rfl, hasType_bvV⟩
      · exact ⟨_, rfl, hasType_bvV⟩
    · exact ⟨_, rfl, hasType_bvV⟩

/-- The remainder and modulo of integers or bit-vectors by a divisor that isn't zero are of
their type. -/
theorem arith_rem_ok {A : Ty} (hA : IntLike A) {env : Env} {v w : Value}
    (hv : HasType O P env v A) (hw : HasType O P env w A) (hz : NonZero w) :
    (∃ r, arith_rem v w = .Ok r ∧ HasType O P env r A) ∧
      (∃ r, arith_mod v w = .Ok r ∧ HasType O P env r A) := by
  cases hA with
  | int =>
    obtain ⟨i, rfl⟩ := hasType_int.mp hv
    obtain ⟨j, rfl⟩ := hasType_int.mp hw
    simp only [NonZero] at hz
    exact ⟨⟨_, by simp [arith_rem, hz]; rfl, hasType_int.mpr ⟨_, rfl⟩⟩,
      ⟨_, by simp [arith_mod, hz]; rfl, hasType_int.mpr ⟨_, rfl⟩⟩⟩
  | bv =>
    obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
    obtain ⟨y, rfl, -⟩ := hasType_bv.mp hw
    simp only [arith_rem, arith_mod, same_bv, decide_true, Bool.and_self, ↓reduceDIte]
    constructor
    · split
      · exact ⟨_, rfl, hv⟩
      · exact ⟨_, rfl, hasType_bvV⟩
    · split
      · exact ⟨_, rfl, hv⟩
      · exact ⟨_, rfl, hasType_bvV⟩

/-- Comparable values of one type compare. -/
theorem arith_lt_ok {A : Ty} (hA : Comparable A) {env : Env} {v w : Value}
    (hv : HasType O P env v A) (hw : HasType O P env w A) : ∃ b, arith_lt v w = .Ok b := by
  cases hA with
  | char =>
    obtain ⟨c, rfl, -⟩ := hasType_char.mp hv
    obtain ⟨d, rfl, -⟩ := hasType_char.mp hw
    exact ⟨_, rfl⟩
  | num hA =>
    cases hA with
    | int =>
      obtain ⟨i, rfl⟩ := hasType_int.mp hv
      obtain ⟨j, rfl⟩ := hasType_int.mp hw
      exact ⟨_, rfl⟩
    | real =>
      obtain ⟨n, d, rfl, -⟩ := hasType_real.mp hv
      obtain ⟨m, e, rfl, -⟩ := hasType_real.mp hw
      exact ⟨_, rfl⟩
    | bv =>
      obtain ⟨x, rfl, -⟩ := hasType_bv.mp hv
      obtain ⟨y, rfl, -⟩ := hasType_bv.mp hw
      simp only [arith_lt, same_bv, decide_true, Bool.and_self, ↓reduceDIte]
      exact ⟨_, rfl⟩

end

section
variable {O : Oracle} {P : Program}

theorem strict_plus : BinStrict O P .Plus (fun _ => arith_plus) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_minus : BinStrict O P .Minus (fun _ => arith_minus) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_times : BinStrict O P .Times (fun _ => arith_times) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_div : BinStrict O P .Division (fun _ => arith_div) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_rem : BinStrict O P .Remainder (fun _ => arith_rem) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_mod : BinStrict O P .Modulo (fun _ => arith_mod) := by
  intro _ _ _ _ _ _ ha hb; rw [eval, ha, hb]
theorem strict_neg : UnStrict O P .UMinus (fun _ => arith_neg) := by
  intro _ _ _ _ ha; rw [eval, ha]
theorem strict_lt : BinStrict O P .LessThan (fun _ v w => boolR (arith_lt v w)) := by
  intro _ _ _ _ v w ha hb; rw [eval, ha, hb]; generalize arith_lt v w = r; cases r <;> rfl
theorem strict_gt : BinStrict O P .GreaterThan (fun _ v w => boolR (arith_lt w v)) := by
  intro _ _ _ _ v w ha hb; rw [eval, ha, hb]; generalize arith_lt w v = r; cases r <;> rfl
theorem strict_le : BinStrict O P .LessEquals (fun _ v w => boolR (arith_le v w)) := by
  intro _ _ _ _ v w ha hb; rw [eval, ha, hb]; generalize arith_le v w = r; cases r <;> rfl
theorem strict_ge : BinStrict O P .GreaterEquals (fun _ v w => boolR (arith_le w v)) := by
  intro _ _ _ _ v w ha hb; rw [eval, ha, hb]; generalize arith_le w v = r; cases r <;> rfl

theorem arith_le_ok {A : Ty} (hA : Comparable A) {env : Env} {v w : Value}
    (hv : HasType O P env v A) (hw : HasType O P env w A) : ∃ b, arith_le v w = .Ok b := by
  obtain ⟨b, hb⟩ := arith_lt_ok hA hw hv
  exact ⟨_, by rw [arith_le, hb]⟩

theorem boolR_ok {env : Env} {r : Result Bool} (h : ∃ b, r = .Ok b) :
    ∃ v, Eventually (fun _ => boolR r) v ∧ HasType O P env v .BooleanType := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨_, Eventually.pure rfl, hasType_bool.mpr ⟨_, rfl⟩⟩

variable {S : Sig} {C : Env → Id → List Value → Prop} {Φ : Env → Prop} {Γ : List (Id × Ty)}
  {a b : Expr} {A : Ty}

/-- The sum of numbers of a numeric type. -/
theorem Typed.plusN (hO : O.Sound) (hA : Num A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.Plus a b) A :=
  .bin hO strict_plus ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨r, h, ht⟩ := (arith_ok hA hv hw).1
    exact ⟨r, Eventually.pure h, ht⟩

/-- The difference of numbers of a numeric type. -/
theorem Typed.minusN (hO : O.Sound) (hA : Num A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.Minus a b) A :=
  .bin hO strict_minus ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨r, h, ht⟩ := (arith_ok hA hv hw).2.1
    exact ⟨r, Eventually.pure h, ht⟩

/-- The product of numbers of a numeric type. -/
theorem Typed.timesN (hO : O.Sound) (hA : Num A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.Times a b) A :=
  .bin hO strict_times ha hb fun _ _ _ _ _ _ _ hv hw => by
    obtain ⟨r, h, ht⟩ := (arith_ok hA hv hw).2.2
    exact ⟨r, Eventually.pure h, ht⟩

/-- The negation of a number of a numeric type. -/
theorem Typed.negN (hO : O.Sound) (hA : Num A) (ha : Typed O P S C Φ Γ a A) :
    Typed O P S C Φ Γ (.UMinus a) A :=
  .un hO strict_neg ha fun _ _ _ _ _ hv => by
    obtain ⟨r, h, ht⟩ := arith_neg_ok hA hv
    exact ⟨r, Eventually.pure h, ht⟩

/-- The quotient of numbers of a numeric type, where the divisor isn't zero. -/
theorem Typed.divN (hO : O.Sound) (hA : Num A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A)
    (hz : ∀ env, Sat O P Γ env → Φ env → ∀ w, Evals O P env b w → NonZero w) :
    Typed O P S C Φ Γ (.Division a b) A :=
  .bin hO strict_div ha hb fun env hs hφ _ w _ hbw hv hw => by
    obtain ⟨r, h, ht⟩ := arith_div_ok hA hv hw (hz env hs hφ w hbw)
    exact ⟨r, Eventually.pure h, ht⟩

/-- The remainder of integers or bit-vectors, where the divisor isn't zero. -/
theorem Typed.remN (hO : O.Sound) (hA : IntLike A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A)
    (hz : ∀ env, Sat O P Γ env → Φ env → ∀ w, Evals O P env b w → NonZero w) :
    Typed O P S C Φ Γ (.Remainder a b) A :=
  .bin hO strict_rem ha hb fun env hs hφ _ w _ hbw hv hw => by
    obtain ⟨r, h, ht⟩ := (arith_rem_ok hA hv hw (hz env hs hφ w hbw)).1
    exact ⟨r, Eventually.pure h, ht⟩

/-- The modulo of integers or bit-vectors, where the divisor isn't zero. -/
theorem Typed.modN (hO : O.Sound) (hA : IntLike A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A)
    (hz : ∀ env, Sat O P Γ env → Φ env → ∀ w, Evals O P env b w → NonZero w) :
    Typed O P S C Φ Γ (.Modulo a b) A :=
  .bin hO strict_mod ha hb fun env hs hφ _ w _ hbw hv hw => by
    obtain ⟨r, h, ht⟩ := (arith_rem_ok hA hv hw (hz env hs hφ w hbw)).2
    exact ⟨r, Eventually.pure h, ht⟩

/-- The comparisons of values of a comparable type. -/
theorem Typed.ltC (hO : O.Sound) (hA : Comparable A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.LessThan a b) .BooleanType :=
  .bin hO strict_lt ha hb fun _ _ _ _ _ _ _ hv hw => boolR_ok (arith_lt_ok hA hv hw)

theorem Typed.gtC (hO : O.Sound) (hA : Comparable A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.GreaterThan a b) .BooleanType :=
  .bin hO strict_gt ha hb fun _ _ _ _ _ _ _ hv hw => boolR_ok (arith_lt_ok hA hw hv)

theorem Typed.leC (hO : O.Sound) (hA : Comparable A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.LessEquals a b) .BooleanType :=
  .bin hO strict_le ha hb fun _ _ _ _ _ _ _ hv hw => boolR_ok (arith_le_ok hA hv hw)

theorem Typed.geC (hO : O.Sound) (hA : Comparable A) (ha : Typed O P S C Φ Γ a A)
    (hb : Typed O P S C Φ Γ b A) : Typed O P S C Φ Γ (.GreaterEquals a b) .BooleanType :=
  .bin hO strict_ge ha hb fun _ _ _ _ _ _ _ hv hw => boolR_ok (arith_le_ok hA hw hv)

end

end Stainless.Typing
