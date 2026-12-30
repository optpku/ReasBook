/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_RoundedFloat

namespace FlatnessBits.Rounded
open scoped Matrix
open Central
variable {ι : Type} [Fintype ι]

theorem dot_error {v e : ι → ℝ} {R : ℝ} (hR : 0 ≤ R) (b : ℕ)
    (hv : ∀ i, |v i| * grid b ≤ R) (he : ∀ i, |e i| ≤ grid (places (Fintype.card ι) b)) :
    |v ⬝ᵥ e| ≤ tol (Fintype.card ι) * R := by
  let k := Fintype.card ι
  have hp := grid_pos b
  calc
    _ ≤ ∑ i, |v i * e i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : ι, R / grid b * grid (places k b) := by
      apply Finset.sum_le_sum
      intro i _
      rw [abs_mul]
      exact mul_le_mul ((le_div_iff₀ hp).mpr (hv i)) (he i) (abs_nonneg _) (by positivity)
    _ = (k * grid (places k b) / grid b) * R := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
      unfold k
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ hp).mpr (allowance k b)) hR

theorem errors {T U : State ι} {w : ι → ℝ} {b : ℕ}
    (hb : Box T w (grid b)) (hc : Close T U (grid (places (Fintype.card ι) b)))
    (v : ι → ℝ) :
    |v ⬝ᵥ (col U.2 - col T.2)| ≤ tol (Fintype.card ι) * rad (v ᵥ* realMat T.1) ∧
    ∀ i, |(v ᵥ* realMat U.1) i - (v ᵥ* realMat T.1) i| ≤
      tol (Fintype.card ι) * rad (v ᵥ* realMat T.1) := by
  have h := thickness (grid_pos b) hb v
  refine ⟨dot_error (nn _) b h hc.2,fun i => ?_⟩
  rw [← Pi.sub_apply,← Matrix.vecMul_sub]
  exact dot_error (nn _) b h (fun j => hc.1 j i)

end FlatnessBits.Rounded
