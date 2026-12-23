/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_7_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped BigOperators Matrix.Norms.L2Operator
section
variable {n m : ℕ}
variable {ρ : (Fin n → ℝ) → ℝ} [IsVectorNorm ρ]
namespace GeneralizedCompositeNonsmoothTrustRegionMethod

-- S-123-L327
recall _root_.GeneralizedCompositeNonsmoothTrustRegionMethod.exists_stationaryAccumulationPoint (method : _root_.GeneralizedCompositeNonsmoothTrustRegionMethod n m l2Norm)
    (h_growth : SatisfiesHessianApproximationCondition14712 method)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Chapter14.Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧
        Tendsto (method.iterate ∘ φ) atTop (nhds xStar) ∧
        IsClarkeStationaryPoint method.problem xStar

end GeneralizedCompositeNonsmoothTrustRegionMethod
end
end
