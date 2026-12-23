/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_9
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10.Executed

noncomputable section
open Filter
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace TrustRegionAlgorithm

-- S-053-L28
recall _root_.TrustRegionAlgorithm.liminf_gradientNorm_zero_of_infinite_executed_successes {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0GradientConvergence f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    (hs : Set.Infinite {k | A.textbookStageAt k ∧ A.successfulAt k}) :
    liminf A.gradientNormAt atTop = 0

#check @trustRegionAlgorithm_liminf_gradientNorm_eq_zero

end TrustRegionAlgorithm
end
