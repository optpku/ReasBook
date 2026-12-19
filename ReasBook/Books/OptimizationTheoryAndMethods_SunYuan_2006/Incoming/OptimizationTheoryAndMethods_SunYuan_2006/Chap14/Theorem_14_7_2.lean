/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_7_2
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open scoped SunYuanFirstOrder Matrix.Norms.L2Operator
section
variable {n m : ℕ}

-- S-122-L60
recall _root_.compositeNonsmoothTrustRegion_exists_stationaryAccumulationPoint (method : CompositeNonsmoothTrustRegionMethod n m l2Norm)
    (h_nostop : ∀ k : ℕ, 1 ≤ k → ¬ method.stopsAt k)
    (h_bounded : Bornology.IsBounded (Set.range method.iterate)) :
    ∃ xStar : Chapter14.Point n, ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (method.iterate ∘ φ) atTop (nhds xStar) ∧
        IsClarkeStationaryPoint method.problem xStar

end
end
