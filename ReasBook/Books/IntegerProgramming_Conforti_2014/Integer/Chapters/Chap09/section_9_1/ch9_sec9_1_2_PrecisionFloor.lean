/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionTrim

/-! A dyadic witness extracted from real data. The floor on real numbers
is used only for existence, never as a unit-cost instruction. -/
namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}

noncomputable def down (k : ℕ) (x : ℝ) : ℚ := Rat.divInt ⌊x * 2 ^ k⌋ ((2 : ℤ) ^ k)

theorem down_cast (k : ℕ) (x : ℝ) :
    (down k x : ℝ) = (⌊x * 2 ^ k⌋ : ℝ) / 2 ^ k := by
  simp [down,Rat.divInt_eq_div]

theorem down_pos (k : ℕ) (x : ℝ) (hx : 0 ≤ x) : 0 ≤ down k x := by
  apply (Rat.cast_nonneg (K := ℝ)).mp
  rw [down_cast]
  exact div_nonneg (by exact_mod_cast (Int.floor_nonneg.mpr (by positivity : 0 ≤ x * 2 ^ k))) (by positivity)

theorem down_error (k : ℕ) (x : ℝ) : |(down k x : ℝ) - x| ≤ 1 / 2 ^ k := by
  rw [down_cast,div_sub' (by positivity : (2:ℝ) ^ k ≠ 0),abs_div,abs_of_pos (by positivity : (0:ℝ) < 2 ^ k)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [mul_comm (2 ^ k : ℝ)]
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x * 2 ^ k)],
    by linarith [Int.floor_le (x * 2 ^ k)]⟩

theorem reduced (u v : ℤ) (hv : v ≠ 0) :
    EncodingSize.rational (Rat.divInt u v) ≤ u.natAbs.size + v.natAbs.size + 1 := by
  have hn : (Rat.divInt u v).num.natAbs ≤ u.natAbs := by
    by_cases hz : u = 0
    · rw [(Rat.divInt_eq_zero hv).mpr hz]
      simp
    exact Int.natAbs_le_of_dvd_ne_zero (Rat.num_dvd u hv) hz
  have hd : (Rat.divInt u v).den ≤ v.natAbs := by
    simpa using Int.natAbs_le_of_dvd_ne_zero (Rat.den_dvd u v) hv
  rw [EncodingSize.rational_eq]
  exact Nat.add_le_add (Nat.add_le_add (Nat.size_le_size hn) (Nat.size_le_size hd)) le_rfl

theorem down_size (k : ℕ) (x : ℝ) (hx : |x| ≤ 2 ^ k) :
    EncodingSize.rational (down k x) ≤ 3 * k + 4 := by
  have ha : |x * 2 ^ k| ≤ (2:ℝ) ^ (k + k) := by
    rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ k),pow_add]
    gcongr
  have hb : |(⌊x * 2 ^ k⌋ : ℝ)| < (2:ℝ) ^ (k + k + 2) := by
    rw [pow_add _ (k + k) 2]
    have ho : (1:ℝ) ≤ 2 ^ (k + k) := one_le_pow₀ (by norm_num)
    exact abs_lt.mpr ⟨by linarith [(abs_le.mp ha).1,Int.lt_floor_add_one (x * 2 ^ k)],
      by linarith [(abs_le.mp ha).2,Int.floor_le (x * 2 ^ k)]⟩
  have hn : ⌊x * 2 ^ k⌋.natAbs.size ≤ k + k + 2 := by
    apply Nat.size_le.mpr
    rw [← Int.cast_abs,← Int.natCast_natAbs,Int.cast_natCast] at hb
    exact_mod_cast hb
  have hd : ((2:ℤ) ^ k).natAbs.size ≤ k + 1 := by
    apply Nat.size_le.mpr
    rw [Int.natAbs_pow]
    change 2 ^ k < 2 ^ (k + 1)
    exact pow_lt_pow_right₀ (by decide) (by omega)
  apply (reduced _ _ (by positivity)).trans
  omega

end FlatnessBits.Precision
