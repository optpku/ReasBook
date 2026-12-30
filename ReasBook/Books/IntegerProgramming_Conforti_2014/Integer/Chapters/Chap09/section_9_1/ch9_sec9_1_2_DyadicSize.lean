/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import Mathlib
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap01.section_1_3.ch1_sec1_3_1_definition_1_12

/-! Dyadic upper and lower estimates for the rational encoding of Chapter 1. -/
namespace FlatnessBits.DyadicSize

theorem upper (q : ℚ) (k : ℕ) (h : EncodingSize.rational q ≤ k) :
    q ≤ (2 : ℚ)^k := by
  rw [EncodingSize.rational_eq] at h
  have hn : q.num.natAbs < 2^k := Nat.size_le.mp (by omega)
  have hd : (1 : ℚ) ≤ q.den := by exact_mod_cast q.den_pos
  calc
    q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    _ ≤ (2 : ℚ)^k := by
      rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one hd)]
      calc
        (q.num : ℚ) ≤ (q.num.natAbs : ℚ) := by
          simpa only [Int.cast_natCast] using (Int.cast_le (R := ℚ)).mpr (Int.le_natAbs (a := q.num))
        _ ≤ (2 : ℚ)^k := by exact_mod_cast hn.le
        _ ≤ _ := le_mul_of_one_le_right (by positivity) hd

private theorem inv_size (q : ℚ) (hp : 0 < q) :
    EncodingSize.rational q⁻¹ = EncodingSize.rational q := by
  have h := Rat.num_pos.mpr hp
  rw [EncodingSize.rational_eq, EncodingSize.rational_eq, Rat.den_inv_of_ne_zero hp.ne',
    Rat.num_inv, Int.sign_eq_one_of_pos h, one_mul, Int.natAbs_natCast, add_comm q.den.size]

theorem lower (q : ℚ) (k : ℕ) (h : EncodingSize.rational q ≤ k) (hp : 0 < q) :
    1 ≤ (2 : ℚ)^k * q := by
  exact (inv_le_iff_one_le_mul₀ hp).mp (upper q⁻¹ k (by rwa [inv_size q hp]))

theorem outer (q : ℚ) (k : ℕ) (hq : EncodingSize.rational q ≤ k) :
    ((2 : ℚ)^k)⁻¹ ^ 2 * q ≤ 1 := by
  rw [inv_pow, inv_mul_le_iff₀ (by positivity), mul_one, sq]
  exact (upper q k hq).trans
    (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num)))

theorem inner (q s : ℚ) (k : ℕ) (hq : EncodingSize.rational q ≤ k)
    (hs : EncodingSize.rational s ≤ k) (hp : 0 < s) :
    ((2 : ℚ)^(2*k))⁻¹ ^ 2 * q ≤ s^2 := by
  have hl : ((2 : ℚ)^k)⁻¹ ≤ s := by
    rw [inv_le_iff_one_le_mul₀ (by positivity), mul_comm]
    exact lower s k hs hp
  calc
    _ = ((2 : ℚ)^k)⁻¹ ^ 2 * (((2 : ℚ)^k)⁻¹ ^ 2 * q) := by
      rw [two_mul, pow_add, mul_inv, mul_pow, mul_assoc]
    _ ≤ ((2 : ℚ)^k)⁻¹ ^ 2 := mul_le_of_le_one_right (by positivity) (outer q k hq)
    _ ≤ s^2 := pow_le_pow_left₀ (by positivity) hl _

theorem factor_size (k : ℕ) :
    EncodingSize.rational ((2 : ℚ)^k) ≤ k + 3 ∧
      EncodingSize.rational (((2 : ℚ)^k)⁻¹) ≤ k + 3 := by
  rw [inv_size _ (by positivity), and_self]
  rw [show (2 : ℚ)^k = ((2^k : ℕ) : ℚ) by norm_cast]
  simp only [EncodingSize.rational_eq,Rat.num_natCast,Rat.den_natCast,Int.natAbs_natCast,
    Nat.size_pow,Nat.size_one]
  omega

end FlatnessBits.DyadicSize
