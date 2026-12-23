/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_5
import ReasLib.Optimization.Algorithms.TrustRegion.ApproximateSolution

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Exercise_6_3.lean
If `β₂ ∈ (0, 1]` and `s_k` satisfies the fraction-of-Cauchy-decrease condition, then
there exists `β ∈ (0, 1]` such that
`q^(k) 0 - q^(k) (s_k) ≥ β * ‖g_k‖ * min {Δ_k, ‖g_k‖ / ‖B_k‖₂}`.
Here `q^(k)` is the quadratic model `P`, `‖B_k‖₂` is `P.hessianOperatorNorm`, and the source
branch hypothesis is the canonical owner predicate `P.hasFractionCauchyDecrease β₂ sk`. -/
#check (_root_.TrustRegionSubproblem.exists_predictedReductionFactor_of_hasFractionCauchyDecrease :
  ∀ {n : ℕ} (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : EuclideanSpace ℝ (Fin n)),
    β₂ ∈ Set.Ioc (0 : ℝ) 1 →
    P.hasFractionCauchyDecrease β₂ step →
    ∃ β ∈ Set.Ioc (0 : ℝ) 1,
      β * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) ≤
        P.predictedReduction step)
