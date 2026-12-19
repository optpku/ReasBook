/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.TrustRegion.CauchyDecrease
import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_3_9
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_2_2
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_4.Multiplier

noncomputable section

open Filter
open scoped LeastSquares Matrix.Norms.L2Operator

namespace TrustRegionLm

variable {m n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)

/-- Even a rejected, inexact step satisfies a uniform comparison with its
squared length near a positive definite Gauss–Newton matrix. -/
lemma predictedReduction_bound
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k j : ℕ) (hk : run.activeAt k) (hj : j ≤ run.acceptIndex k)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B)
    (hb : ‖gaussNewtonNormalMatrix r (run k)‖ ≤ B)
    (hl : ∀ s : Point, μ * ‖s‖^2 ≤
      dotProduct s ((gaussNewtonNormalMatrix r (run k)).mulVec s)) :
    let P := run.subproblem k j hk hj
    let s := run.step k j
    0 < P.predictedReduction s ∧
      TrustRegion.decreaseFactor run.β₂ μ B * ‖s‖^2 ≤ P.predictedReduction s ∧
      P.predictedReduction s = -(dotProduct (g[r](run k)) s) -
        1 / 2 * dotProduct s ((gaussNewtonNormalMatrix r (run k)).mulVec s) := by
  let P := run.subproblem k j hk hj
  let s := run.step k j
  have he : P.predictedReduction s = -(dotProduct (g[r](run k)) s) -
      1 / 2 * dotProduct s ((gaussNewtonNormalMatrix r (run k)).mulVec s) := by
    simp [P, s, TrustRegionSubproblem.predictedReduction_eq,
      TrustRegionSubproblem.quadraticModel_eq,
      TrustRegionLevenbergMarquardtAlgorithm.subproblem, leastSquaresTrustRegionSubproblem,
      gaussNewtonNormalMatrix_eq, trustRegionLevenbergMarquardtGradient, leastSquaresGradient]
    ring
  have hg : 0 < ‖P.gradient‖ := lt_of_le_of_lt run.epsilon_nonneg hk
  have hH : 0 ≤ P.hessianOperatorNorm := by
    simp [TrustRegionSubproblem.hessianOperatorNorm_eq]
  have hHB : P.hessianOperatorNorm ≤ B := by
    rw [TrustRegionSubproblem.hessianOperatorNorm_eq]
    exact hb
  have hq : P.predictedReduction s ≤ ‖P.gradient‖ * ‖s‖ - 1 / 2 * (μ * ‖s‖^2) := by
    rw [he]
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left (hl _) (by norm_num))
    have hd : dotProduct (g[r](run k)) s = inner ℝ s P.gradient := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp
      rfl
    rw [hd, mul_comm]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hc := P.predictedReductionLowerBound_ofApproximateSolution run.β₂ s run.beta2_mem
    (run.step_isApproximateSolution_of_activeAt k j hk hj)
  have hp := TrustRegion.predicted_decrease_bound run.beta2_mem.1 hμ hB hg hH hHB
    P.radius_pos (norm_nonneg s) (run.step_norm_le_trialRadius_of_activeAt k j hk hj) hq hc
  exact ⟨hp.1, hp.2, he⟩

/-- On a sufficiently short step inside a ball of positive curvature,
fractional Cauchy decrease bounds the gradient by the step length. -/
lemma gradient_bound
    (r : Point → ResidualVector)
    (run : TrustRegionLevenbergMarquardtAlgorithm r (residualJacobianMatrix r))
    (k j : ℕ) (hk : run.activeAt k) (hj : j ≤ run.acceptIndex k)
    {μ B : ℝ} (hμ : 0 < μ) (hB : 0 < B)
    (hb : ‖gaussNewtonNormalMatrix r (run k)‖ ≤ B)
    (hl : ∀ s : Point, μ * ‖s‖^2 ≤
      dotProduct s ((gaussNewtonNormalMatrix r (run k)).mulVec s))
    (hs : ‖run.step k j‖ < 1 / 2 * run.β₂ * run.trialRadius k j) :
    1 / 2 * run.β₂ * ‖g[r](run k)‖ ≤ B * ‖run.step k j‖ := by
  let P := run.subproblem k j hk hj
  let s := run.step k j
  obtain ⟨_, _, he⟩ := predictedReduction_bound r run k j hk hj hμ hB hb hl
  have hg : 0 < ‖P.gradient‖ := lt_of_le_of_lt run.epsilon_nonneg hk
  have hH : 0 ≤ P.hessianOperatorNorm := by
    simp [TrustRegionSubproblem.hessianOperatorNorm_eq]
  have hHB : P.hessianOperatorNorm ≤ B := by
    rw [TrustRegionSubproblem.hessianOperatorNorm_eq]
    exact hb
  have hq : P.predictedReduction s ≤ ‖P.gradient‖ * ‖s‖ - 1 / 2 * (μ * ‖s‖^2) := by
    rw [he]
    apply sub_le_sub _ (mul_le_mul_of_nonneg_left (hl _) (by norm_num))
    have hd : dotProduct (g[r](run k)) s = inner ℝ s P.gradient := by
      rw [EuclideanSpace.inner_eq_star_dotProduct]
      simp
      rfl
    rw [hd, mul_comm]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have hc := P.predictedReductionLowerBound_ofApproximateSolution run.β₂ s run.beta2_mem
    (run.step_isApproximateSolution_of_activeAt k j hk hj)
  exact TrustRegion.gradient_bound_of_small_step run.beta2_mem.1 hg hB hH hHB
    (hq.trans (sub_le_self _ (by positivity))) hc hs

end TrustRegionLm
