/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_UniformWidth
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_FrontierWeight

/-! A computable budget for the number of branch expansions. Only the
exponent is rounded up. The polynomial prefactor is retained exactly. -/
namespace FlatnessBits.QueueLimit

def width (n : ℕ) := n * (n + 1) * 2 ^ ((n * (n - 1) + 3) / 4)

theorem majorant (n : ℕ) : flat_direction_bound n ≤
    min (width n : ℝ) (2 ^ (2 * n + n * n)) := by
  refine le_min ?_ (UniformWidth.majorant n)
  let m := n * (n - 1)
  have hm : m ≤ (m + 3) / 4 * 4 := by omega
  have he : (m : ℝ) / 4 ≤ (((m + 3) / 4 : ℕ) : ℝ) := by
    rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4)]
    exact_mod_cast hm
  rw [width, Nat.cast_mul, Nat.cast_mul, Nat.cast_add,
    Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast, flat_direction_bound]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le (by norm_num) he)
    (by positivity)

theorem cap (n : ℕ) : ProjectedLayers.cap n ≤ width (n + 1) + 1 := by
  apply Nat.ceil_le.mpr
  rw [Nat.cast_add, Nat.cast_one]
  exact add_le_add_left ((majorant _).trans (min_le_left _ _)) _

def limit : ℕ → ℕ
  | 0 => 1
  | n + 1 => (width (n + 1) + 2) * limit n

theorem enough (k : ℕ) : FrontierWeight.weight k ≤ limit k := by
  induction k with
  | zero => exact le_rfl
  | succ n ih =>
    rw [FrontierWeight.weight, limit]
    exact Nat.mul_le_mul (Nat.add_le_add_right (cap n) 1) ih

end FlatnessBits.QueueLimit
