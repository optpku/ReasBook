/-
Authors: Ziyu Wang, Zaiwen Wen
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: TropicalFatFish/ReasBook-integer-programming@d380aaa277a7a97379616d8bd2809e751c1052f4:ReasBook/Books/IntegerProgramming_Conforti_2014/README.md (Confirmed formalization attribution).
Attribution scope: project formalization contributors, confirmed by the submitter on 2026-11-04.
-/

/- Released under Apache 2.0 license as described in the file LICENSE. -/
import IntegerProgramming_Conforti_2014.Integer.Chapters.Chap09.section_9_1.ch9_sec9_1_2_MomentEnergy

/-! The residual budget controls the full outer radius. No list of
vertices, lower bound on slacks, or division by a slack is used. -/
namespace FlatnessBits.Moment
open FlatnessSupport
open scoped Matrix
variable {m n : ℕ} (U : Matrix (Fin m) (Fin n) ℝ) (s w : Fin m → ℝ) (y : Fin n → ℝ)

theorem energy_upper (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, euclideanNorm (U i) ≤ s i)
    (hy : ∀ i, U i ⬝ᵥ y ≤ s i) :
    ∑ i, w i * (U i ⬝ᵥ y) ^ 2 ≤ euclideanNorm y * mass s w +
      (1 - euclideanNorm y) * (∑ i, w i * s i * (U i ⬝ᵥ y)) := by
  rw [mass,Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have lo : -(U i ⬝ᵥ y) ≤ s i * euclideanNorm y :=
    (neg_le_abs _).trans ((abs_dotProduct_le_euclideanNorm_mul _ _).trans
      (mul_le_mul_of_nonneg_right (hu i) (euclideanNorm_nonneg y)))
  have h := mul_nonneg (hw i) (mul_nonneg (sub_nonneg.mpr (hy i))
    (show 0 ≤ s i * euclideanNorm y + U i ⬝ᵥ y by linarith))
  linarith only [h]

theorem radius (hw : ∀ i, 0 ≤ w i) (hu : ∀ i, euclideanNorm (U i) ≤ s i)
    (hy : ∀ i, U i ⬝ᵥ y ≤ s i) (he : residue U s w < 1)
    (h : mass s w + (n + 1 : ℝ) * residue U s w ≤ n + 1) :
    euclideanNorm y ≤ n + 1 := by
  by_contra! ht
  have h1 : 1 ≤ euclideanNorm y := by linarith [show (0 : ℝ) ≤ n by positivity]
  have hc (j : Fin n) : |y j| ≤ euclideanNorm y :=
    (norm_le_pi_norm y j).trans (norm_le_euclideanNorm y)
  have hq := bound_error U s w y h1 hc
  have hm : mass s w < euclideanNorm y * (1 - residue U s w) := by
    have H := mul_lt_mul_of_pos_right ht (sub_pos.mpr he)
    linarith only [H,h]
  have hp := mul_lt_mul_of_pos_left hm (zero_lt_one.trans_le h1)
  linarith only [hp,hq,energy_upper U s w y hw hu hy]

/-- Any sufficiently accurate rational approximation of exact balanced
moments fits the budget. -/
theorem reserve (hm : mass s w ≤ n + (1 : ℝ) / 2)
    (hr : residue U s w ≤ 1 / (2 * (n + 1 : ℝ))) :
    residue U s w < 1 ∧ mass s w + (n + 1 : ℝ) * residue U s w ≤ n + 1 := by
  have hn : (0 : ℝ) ≤ n := by positivity
  constructor
  · exact hr.trans_lt ((div_lt_iff₀ (by positivity)).mpr (by linarith))
  · have H := (le_div_iff₀ (by positivity)).mp hr
    linarith only [H,hm]

end FlatnessBits.Moment
