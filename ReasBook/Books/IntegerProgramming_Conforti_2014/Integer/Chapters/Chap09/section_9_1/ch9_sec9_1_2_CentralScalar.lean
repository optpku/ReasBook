/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_CentralRoot

namespace FlatnessBits.Central
open scoped Matrix
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def rate (k : ℕ) : ℚ := 1 / (64 * (k + 1 : ℚ))

theorem rate_bounds (k : ℕ) :
    0 < (rate k : ℝ) ∧ (rate k : ℝ) ≤ 1 / 64 ∧
    (k : ℝ) * (rate k : ℝ) ≤ 1 / 64 := by
  have he : (rate k : ℝ) = 1 / (64 * (k + 1 : ℝ)) := by simp [rate]
  rw [he]
  have h : 0 < 64 * (k + 1 : ℝ) := by positivity
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_iff₀ h]
    linarith [Nat.cast_nonneg (α := ℝ) k]
  · rw [← mul_div_assoc,div_le_iff₀ h]
    linarith

theorem decay (k : ℕ) {s : ℝ} (hs : 0 < s) (ht : s ≤ 1 / 64)
    (hk : (k : ℝ) * s ≤ 1 / 64) :
    (1 + 4 * s ^ 2)^k * (1 - s / 4) ≤ 1 - s / 8 := by
  let x := 4 * s ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x ≤ 1 := by unfold x; nlinarith
  have ha : (k : ℝ) * x ≤ s / 16 := by
    unfold x
    nlinarith [mul_le_mul_of_nonneg_right hk hs.le]
  have hb : 1 - s / 16 ≤ (1 - x)^k := by
    have h := one_add_mul_le_pow (by linarith : -2 ≤ -x) k
    rw [sub_eq_add_neg 1 x]
    linarith
  have hc : (1 + x)^k * (1 - s / 16) ≤ 1 := by
    apply (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ (1 + x)^k)).trans
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  calc
    _ ≤ (1 + x)^k * ((1 - s / 16) * (1 - s / 8)) :=
      mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
    _ ≤ _ := by rw [← mul_assoc]; exact mul_le_of_le_one_left (by linarith) hc

theorem transverse {s R p : ℝ} (hs : 0 < s) (ht : s ≤ 1 / 64) :
    (R + s * p)^2 ≤ (1 + 2 * s^2)^2 * (R^2 + (1 - s / 4)^2 * p^2) := by
  have h : s^2 + 1/2 ≤ (1 + 2 * s^2)^2 * (1 - s / 4)^2 := by
    apply le_trans _ (le_mul_of_one_le_left (sq_nonneg _) (by nlinarith : 1 ≤ (1 + 2 * s^2)^2))
    nlinarith
  have h' : 1 + 2 * s^2 ≤ (1 + 2 * s^2)^2 := by nlinarith [sq_nonneg (s^2)]
  nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg p),
    mul_le_mul_of_nonneg_right h' (sq_nonneg R),sq_nonneg (2*s*R-p)]

end FlatnessBits.Central
