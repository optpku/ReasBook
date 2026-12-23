/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_5_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter Topology Chapter14
namespace TwoToleranceBundleMethod
variable {n : ℕ} {method : TwoToleranceBundleMethod n} {k : ℕ}

-- S-121-L40
recall _root_.TwoToleranceBundleMethod.exists_epsilonOptimal_stage (C : ℝ) (method : TwoToleranceBundleMethod n) {U : Set (Point n)}
    (h_term : HasOpenSublevelTerminationHypotheses method.objective method.initialPoint
      method.shiftedIterate C U)
    (hs : method.SearchControl) (hb : 1 < method.budget)
    {z : Point n} (hz : IsMinOn method.objective Set.univ z)
    {R : ℝ} (hR : ∀ x, method.objective x ≤ method.objective method.initialPoint → ‖x - z‖ ≤ R)
    (hparam : method.budget + method.eta * R ≤ method.epsilon) :
    ∃ k, 1 ≤ k ∧ method.stopsAt k ∧ method.isEpsilonOptimalAt k

end TwoToleranceBundleMethod
end
