/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter06.Theorem_6_1_10.Executed

noncomputable section
open Filter
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace TrustRegionAlgorithm

-- S-051-L43
recall _root_.TrustRegionAlgorithm.existsVerySuccessfulThreshold_with_radius {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ k, A.textbookStageAt k → ε ≤ A.gradientNormAt k → A.Δ k < δ →
      A.verySuccessfulAt k ∧ A.Δ k ≤ A.Δ (k + 1)

#check @TrustRegionAlgorithm.existsVerySuccessfulThreshold_source_ofTrustRegionAssumptionA0

end TrustRegionAlgorithm
end
