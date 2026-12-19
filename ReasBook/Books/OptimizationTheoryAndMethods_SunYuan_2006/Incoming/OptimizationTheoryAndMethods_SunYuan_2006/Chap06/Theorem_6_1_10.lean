/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10.Executed

noncomputable section
open Filter
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace TrustRegionAlgorithm

-- S-052-L32
recall _root_.TrustRegionAlgorithm.tendsto_gradient_zero_of_allActive {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [hg : TrustRegionAssumptionA0GradientConvergence f A.x0 A.subproblem A.s]
    [hr : TrustRegionAssumptionA0Step6SourceFaithful A]
    (ha : ∀ k, A.activeAt k) :
    Tendsto A.g atTop (nhds (0 : Point))

#check @TrustRegionAlgorithm.tendsto_gradient_zero
#check @TrustRegionAlgorithm.exists_first_termination_of_positive_tolerance

end TrustRegionAlgorithm
end
