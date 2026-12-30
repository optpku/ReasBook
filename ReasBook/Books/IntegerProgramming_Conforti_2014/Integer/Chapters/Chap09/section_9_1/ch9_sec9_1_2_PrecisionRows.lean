/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_PrecisionBudget

namespace FlatnessBits.Precision
open Moment FlatnessSupport
open scoped Matrix
variable {m n : ℕ} {H : ℝ}

noncomputable def shrink (n : ℕ) : ℝ := 1 / (4 * (n + 1 : ℝ)^2)
noncomputable def mesh (H : ℝ) := 1 / (128 * H ^ 8)

theorem coord (v : Fin n → ℝ) (i : Fin n) : |v i| ≤ euclideanNorm v :=
  (norm_le_pi_norm v i).trans (norm_le_euclideanNorm v)

theorem from_entries (x : Fin n → ℝ) (hH : 1 ≤ H) (hn : (n : ℝ) ≤ H)
    (hx : ∀ i, |x i| ≤ eps H) : euclideanNorm x ≤ H * eps H := by
  have h0 : 0 < H := by linarith
  have hp : 0 ≤ eps H := by unfold eps; positivity
  apply (sq_le_sq₀ (euclideanNorm_nonneg _) (by positivity : 0 ≤ H * eps H)).mp
  rw [← dotProduct_self_eq_euclideanNorm_sq,dotProduct,mul_pow]
  calc
    _ ≤ ∑ _ : Fin n, (eps H)^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← sq,← sq_abs]
      gcongr
      exact hx i
    _ = (n : ℝ) * (eps H)^2 := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg _)

theorem margin (hH : 1 ≤ H) (hn : (n : ℝ) + 1 ≤ H) {s : ℝ} (hs : 1 ≤ H * s) :
    (H + 1) * eps H ≤ shrink n * s := by
  have h0 : 0 < H := by linarith
  have hi : H⁻¹ ≤ s := (inv_le_iff_one_le_mul₀ h0).mpr (by rwa [mul_comm])
  have hp : 0 ≤ eps H := by unfold eps; positivity
  calc
    _ ≤ 2 * H * eps H := by gcongr; linarith
    _ ≤ 1 / (4 * H ^ 2) * H⁻¹ := by
      unfold eps
      field_simp
      nlinarith
    _ ≤ _ := by unfold shrink; gcongr

theorem inside (hH : 1 ≤ H) (hn : (n : ℝ) + 1 ≤ H)
    (u v : Fin n → ℝ) {s t : ℝ} (hs : 1 ≤ H * s) (hu : euclideanNorm u ≤ s)
    (ht : |t - s| ≤ eps H)
    (hv : ∀ j, |v j - (1 - shrink n) * u j| ≤ eps H) :
    euclideanNorm v ≤ t := by
  let c := 1 - shrink n
  have hc : 0 ≤ c := by
    unfold c shrink
    have h : 1 ≤ 4 * (n + 1 : ℝ)^2 := by nlinarith [show (0:ℝ) ≤ n by positivity]
    exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr h)
  have he := from_entries (v - c • u) hH (by linarith) hv
  have hm : euclideanNorm (c • u) ≤ c * s := by
    rw [euclideanNorm_smul,abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left hu hc
  have hh : euclideanNorm (v - c • u + c • u) ≤
      euclideanNorm (v - c • u) + euclideanNorm (c • u) := by
    simpa [euclideanNorm] using
      norm_add_le (WithLp.toLp 2 (v - c • u)) (WithLp.toLp 2 (c • u))
  rw [sub_add_cancel] at hh
  unfold c at *
  linarith only [he,hm,hh,(abs_le.mp ht).1,margin hH hn hs]

theorem row_error (hH : 1 ≤ H) (hn : (n : ℝ) ≤ H)
    (r x y : Fin n → ℝ) (hr : ∀ j, |r j| ≤ H) (hx : ∀ j, |x j - y j| ≤ mesh H) :
    |r ⬝ᵥ x - r ⬝ᵥ y| ≤ eps H := by
  have h0 : 0 < H := by linarith
  have hp : 0 ≤ mesh H := by unfold mesh; positivity
  calc
    _ ≤ (n : ℝ) * (H * mesh H) := by
      unfold dotProduct
      apply sum_bound
      intro j
      rw [← mul_sub,abs_mul]
      exact mul_le_mul (hr j) (hx j) (abs_nonneg _) h0.le
    _ ≤ H * (H * mesh H) := by gcongr
    _ = eps H := by unfold mesh eps; field_simp

end FlatnessBits.Precision
