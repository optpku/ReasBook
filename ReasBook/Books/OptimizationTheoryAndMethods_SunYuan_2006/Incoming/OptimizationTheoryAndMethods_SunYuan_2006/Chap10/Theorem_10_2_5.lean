/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Theorem_10_2_5
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open StandardPenaltyProblem
section
variable {n m : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)
namespace SimplePenaltyFunctionMethod

-- S-074-L174
recall _root_.SimplePenaltyFunctionMethod.minimalViolationValue_ge_tolerance (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    method.tolerance ≤ method.problem.minimalViolationValue

-- S-074-L184
recall _root_.SimplePenaltyFunctionMethod.violationNorm_tendsto_minimalViolationValue (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely) :
    Tendsto
      (fun k : ℕ ↦ ‖c⁽-⁾[method.problem] (method.subproblemSolution k)‖)
      atTop
      (nhds method.problem.minimalViolationValue)

-- S-074-L197
recall _root_.SimplePenaltyFunctionMethod.accumulationPoint_isMinOn_minimalViolationSet (method : SimplePenaltyFunctionMethod n m)
    (hNoTerminate : method.doesNotTerminateFinitely)
    (hSource : method.AccumulationPointHypotheses)
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (method.subproblemSolution ∘ φ) atTop (nhds xStar)) :
    xStar ∈ method.problem.minimalViolationSet ∧
      IsMinOn method.problem.objective method.problem.minimalViolationSet xStar

end SimplePenaltyFunctionMethod
end
end
