/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_2
import Mathlib.Tactic.Recall

noncomputable section
open Filter Topology Chapter14
open scoped BigOperators
variable {n : ℕ}
namespace MinimumNormConjugateSubgradientMethod
variable {method : MinimumNormConjugateSubgradientMethod n}

-- S-120-L77
recall _root_.MinimumNormConjugateSubgradientMethod.exists_stopping_stage_of_hasOpenSublevelTerminationHypotheses (method : MinimumNormConjugateSubgradientMethod n) (C : ℝ) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U) (h : method.SearchControl) :
    ∃ k : ℕ, 1 ≤ k ∧ method.stopsAt k

end MinimumNormConjugateSubgradientMethod
end
