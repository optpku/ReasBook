/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6
import Mathlib.Tactic.Recall
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6.AllSteps

noncomputable section
open Filter
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace TrustRegionAlgorithm

-- S-050-L56
recall _root_.TrustRegionAlgorithm.trustRegionQuadraticModelErrorBound_allSteps {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [h : TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s]
    (hf : Continuous f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∃ C : ℝ → ℝ, Tendsto C (nhds 0) (nhds 0) ∧
      A.HasQuadraticModelErrorControl M C

end TrustRegionAlgorithm
end
