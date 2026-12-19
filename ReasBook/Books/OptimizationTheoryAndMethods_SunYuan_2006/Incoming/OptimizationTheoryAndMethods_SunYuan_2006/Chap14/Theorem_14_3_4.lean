/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_3_4
import Mathlib.Tactic.Recall

noncomputable section
open Filter Metric
open scoped BigOperators
section
universe u
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- S-117-L56
recall _root_.tendsto_infDist_optimalSolutionSet_zero_of_convexOn (method : SubgradientMethod E)
    [FiniteDimensional ℝ E]
    (h_convex : ConvexOn ℝ Set.univ method.objective)
    (h_solution : Set.Nonempty S⋆[method.objective])
    (h_bounded : Bornology.IsBounded S⋆[method.objective])
    (h_steps : method.HasVanishingNonsummableStepSizes) :
    Tendsto
      (fun k : ℕ ↦ infDist (method.iterate (k + 1)) S⋆[method.objective])
      atTop
      (nhds 0)

end
end
