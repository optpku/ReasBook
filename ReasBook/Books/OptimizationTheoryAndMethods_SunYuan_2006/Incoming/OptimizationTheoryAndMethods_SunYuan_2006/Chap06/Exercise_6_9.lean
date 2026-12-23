/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Exercise_6_10
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import ReasLib.Optimization.Algorithms.TrustRegion.WeightedCauchyPoint

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_9.lean
Part (1). For a nonzero gradient, the linearized weighted trust-region minimizer is the
weighted steepest-descent boundary step. For symmetric scaling this is
`-(Δ_k / ‖D⁻¹ g_k‖₂) D⁻² g_k`.
-/
#check (_root_.GeneralizedTrustRegionSubproblem.generalizedGradientBoundaryStep_eq_of_isLinearizedSolution :
  ∀ {n : ℕ} (P : GeneralizedTrustRegionSubproblem n) {sG : EuclideanSpace ℝ (Fin n)},
    P.gradient ≠ 0 → P.IsLinearizedSolution sG → sG = P.generalizedGradientBoundaryStep)

/- Part (2). The constructed generalized Cauchy point minimizes the quadratic model on the
feasible positive ray through the weighted boundary step. -/
#check (_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyPoint_isCauchyPointOnGradientRay :
  ∀ {n : ℕ} (P : GeneralizedTrustRegionSubproblem n),
    P.IsGeneralizedCauchyPointOnGradientRay P.generalizedCauchyPoint)

/- Part (3). Every such point for a nonzero gradient has the explicit form (6.3.67) under
symmetric scaling, for a scale minimizing the model on the feasible positive ray. -/
#check (_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyPoint_eq :
  ∀ {n : ℕ} (P : GeneralizedTrustRegionSubproblem n) {sC : EuclideanSpace ℝ (Fin n)},
    P.gradient ≠ 0 → P.IsGeneralizedCauchyPointOnGradientRay sC →
      ∃ τk : ℝ, P.IsGeneralizedCauchyScale τk ∧
        sC = -((τk * P.radius / ‖P.inverseTransposeScaledGradient‖) : ℝ) •
          P.generalizedGradientDirection)

/- Part (4). For a nonzero gradient, every minimizing scale satisfies the piecewise formula,
which reduces to (6.3.68) for symmetric scaling. -/
#check (_root_.GeneralizedTrustRegionSubproblem.generalizedCauchyScale_eq_piecewise :
  ∀ {n : ℕ} (P : GeneralizedTrustRegionSubproblem n) {τk : ℝ},
    P.gradient ≠ 0 → P.IsGeneralizedCauchyScale τk →
      τk = if P.generalizedGradientCurvature ≤ 0 then 1
        else min (‖P.inverseTransposeScaledGradient‖ ^ (3 : ℕ) /
          (P.radius * P.generalizedGradientCurvature)) 1)
