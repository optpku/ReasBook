/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint

namespace InteriorPointPenaltyProblem

variable {Point : Type*} {ι : Type*} [Fintype ι]

-- Semantic recall: `IsMinOn` is the canonical mathlib minimizer API, and
-- `Definition_10_3_extra_1` now owns the strict-feasible and penalty-function surfaces.

section

variable (problem : InteriorPointPenaltyProblem Point ι) (x : ℝ → Point)

private theorem barrierSum_nonneg
    (hpositive : problem.HasPositiveBarrierValues)
    {x : Point} (hx : x ∈ problem.strictFeasibleSet) :
    0 ≤ problem.barrierSum x := by
  classical
  rw [problem.barrierSum_apply]
  exact Finset.sum_nonneg fun i _ ↦ le_of_lt (hpositive (hx i))

#check @_root_.InteriorPointPenaltyProblem.penaltyValue_antitone

#check @_root_.InteriorPointPenaltyProblem.barrierSum_monotone

#check @_root_.InteriorPointPenaltyProblem.objective_antitone

end

end InteriorPointPenaltyProblem
