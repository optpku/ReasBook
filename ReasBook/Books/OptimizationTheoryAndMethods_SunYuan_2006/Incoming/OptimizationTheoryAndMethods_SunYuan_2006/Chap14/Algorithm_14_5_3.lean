/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_5_3
import ReasLib.Optimization.Algorithms.Subgradient.Bundle

/-- The library formulation assumes acceptance by the selected subgradient.
The chapter's two-tolerance variant does not require that condition at every trial. -/
theorem BundleMethod.trialSubgradient_inner_ge {n : ℕ} (method : BundleMethod n) {k : ℕ} (hk : 1 ≤ k)
    (hcont : method.eta < ‖method.direction k‖) :
    inner ℝ (method.subgradient (k + 1)) (method.direction k) ≥
      -(method.m1 * ‖method.direction k‖ ^ 2) :=
  (satisfiesConjugateSubgradientAcceptanceTest_iff _ _ _).mp
    (method.trialSubgradient_acceptsAt hk hcont)
