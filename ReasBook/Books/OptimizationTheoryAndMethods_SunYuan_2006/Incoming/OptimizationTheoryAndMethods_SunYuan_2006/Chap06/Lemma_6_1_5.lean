/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import ReasLib.Optimization.Algorithms.TrustRegion.ApproximateSolution

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Lemma_6_1_5.lean
Sun and Yuan, Optimization Theory and Methods, Lemma 6.1.5. A feasible step for (6.1.1)
either has model value at most the Cauchy point's value (6.1.38) or achieves a fraction
`β₂` of the Cauchy predicted reduction (6.1.39). The predicted reduction is
`Pred_k = q^(k) 0 - q^(k) step`. The bound uses the full radius when the Hessian
operator norm `‖B_k‖₂` vanishes, as in Lemma 6.1.4. The subproblem data and Cauchy
point are introduced in `Definition_6_1_extra_1` and `Definition_6_1_extra_3`.
-/
#check (_root_.TrustRegionSubproblem.predictedReductionLowerBound_ofApproximateSolution :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n)),
    β₂ ∈ Set.Ioc (0 : ℝ) 1 →
    P.isApproximateSolution β₂ step →
    P.predictedReduction step ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm))
