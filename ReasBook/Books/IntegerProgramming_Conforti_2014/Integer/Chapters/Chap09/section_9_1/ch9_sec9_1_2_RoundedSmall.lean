/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedRun

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

theorem unit_small (u : ι → ℚ) (i : ι) : |unit u i| ≤ 1 := by
  by_cases h : col u = 0
  · simp [unit,h]
  apply (coordinate _ i).trans
  rw [rad,normalized _ h,Real.sqrt_one]

theorem offset_small (u : ι → ℚ) : |offset u| ≤ 1 := by
  by_cases h : col u = 0
  · simp [offset,h,rad]
  obtain ⟨hl,hu⟩ := tolerance u h
  obtain ⟨hs,ht,_⟩ := rate_bounds (Fintype.card ι)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem center_all (B : Sq ι) (c u : ι → ℚ) :
    col (move B c u) = col c - offset u • (realMat B *ᵥ unit u) := by
  by_cases h : col u = 0
  · have hz : u = 0 := by ext i; simpa [col] using congrFun h i
    simp [move,unit,hz,show col (0 : ι → ℚ) = 0 by ext; simp [col]]
  exact center _ _ _ h

theorem sum_small (x y : ι → ℝ) {M D : ℝ} (h : ∀ i, |x i| ≤ M) (g : ∀ i, |y i| ≤ D) :
    |x ⬝ᵥ y| ≤ Fintype.card ι * (M * D) := by
  calc
    _ ≤ ∑ i, |x i * y i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, M * D := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul (h i) (g i) (abs_nonneg _) ((abs_nonneg _).trans (h i))
    _ = _ := by simp

variable [DecidableEq ι]

theorem cut_small (u : ι → ℚ) (i j : ι) :
    |realMat (update u) i j| ≤ 4 := by
  let s := (rate (Fintype.card ι) : ℝ)
  obtain ⟨hs,ht,_⟩ := rate_bounds (Fintype.card ι)
  have h : |(1 : Matrix ι ι ℝ) i j| ≤ 1 := by
    by_cases e : i = j <;> simp [Matrix.one_apply,e]
  have ho : |unit u i * unit u j| ≤ 1 := by
    rw [abs_mul]
    exact mul_le_one₀ (unit_small u i) (abs_nonneg _) (unit_small u j)
  have hr : |-(s / 4) * (unit u i * unit u j)| ≤ 1 := by
    rw [abs_mul,abs_neg,abs_of_pos (by unfold s; positivity : 0 < s / 4)]
    exact mul_le_one₀ (by unfold s; linarith) (abs_nonneg _) ho
  simp only [shape,cut,Matrix.smul_apply,smul_eq_mul,Matrix.add_apply,Matrix.vecMulVec_apply]
  rw [abs_mul,abs_of_pos (by positivity : 0 < 1 + 4 * s ^ 2)]
  exact (mul_le_mul (show 1 + 4 * s^2 ≤ 2 by unfold s; nlinarith)
    ((abs_add_le _ _).trans (add_le_add h hr)) (abs_nonneg _) (by norm_num)).trans (by norm_num)

end FlatnessBits.Rounded
