/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Theorem_14_4_2
import Mathlib.Tactic.Recall

noncomputable section
open Filter
open Chapter14
section
variable {n : ℕ}
local notation "Point" => Chapter14.Point n
namespace EpigraphCuttingPlaneMethod

-- S-119-L40
#check @_root_.EpigraphCuttingPlaneMethod.lowerValue_tail_monotone
example (method : EpigraphCuttingPlaneMethod n) :
    Monotone (fun k : ℕ ↦ method.lowerValue (k + 2)) := by
  apply _root_.EpigraphCuttingPlaneMethod.lowerValue_tail_monotone <;> assumption

-- S-119-L50. Unbounded escape can leave a gap. See checks/CuttingPlane.lean.
#check EpigraphCuttingPlaneMethod.lowerValue_tail_tendsto_optimalValue
#check EpigraphCuttingPlaneMethod.lowerValue_tail_tendsto_optimalValue_of_bounded
example (method : EpigraphCuttingPlaneMethod n)
    (hb : BddBelow (method.objective '' method.feasibleSet))
    (hr : ¬ Tendsto (fun k : ℕ => ‖method.iterate (k + 1)‖) atTop atTop) :
    Tendsto (fun k : ℕ => method.lowerValue (k + 2)) atTop (nhds method.optimalValue) :=
  (method.lowerValue_tail_tendsto_optimalValue hb hr).2

-- S-119-L63
#check @_root_.EpigraphCuttingPlaneMethod.accumulationPoint_isMinOn_feasibleSet
example (method : EpigraphCuttingPlaneMethod n)
    (hBoundedBelow : BddBelow (method.objective '' method.feasibleSet))
    {xStar : Point} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxStar : Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar)) :
    xStar ∈ method.feasibleSet ∧
      IsMinOn method.objective method.feasibleSet xStar := by
  apply _root_.EpigraphCuttingPlaneMethod.accumulationPoint_isMinOn_feasibleSet <;> assumption

end EpigraphCuttingPlaneMethod
end
end
