/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import ReasLib.Optimization.Algorithms.TrustRegion.CauchyPoint

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Lemma_6_1_4.lean
Sun and Yuan, Optimization Theory and Methods, Lemma 6.1.4. The predicted reduction at
the Cauchy point has a full-radius lower bound when the Hessian operator norm vanishes.
-/
#check (_root_.TrustRegionSubproblem.cauchyPointPredictedReductionLowerBound :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n),
    P.predictedReduction P.cauchyPoint ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm))

#check (_root_.TrustRegionSubproblem.cauchyPointPredictedReductionLowerBoundScaled :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (β₂ : ℝ),
    0 ≤ β₂ → β₂ * P.predictedReduction P.cauchyPoint ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm))

#check (_root_.TrustRegionSubproblem.predictedReduction_eq_negGradientStep :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (α : ℝ),
    P.predictedReduction (-(α : ℝ) • P.gradient) =
      α * ‖P.gradient‖ ^ (2 : ℕ) - (1 / 2 : ℝ) * α ^ (2 : ℕ) * P.gradientCurvature)

#check (_root_.TrustRegionSubproblem.gradientCurvature_le_operatorNorm_mul_norm_sq :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n),
    P.gradientCurvature ≤ P.hessianOperatorNorm * ‖P.gradient‖ ^ (2 : ℕ))
