/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import ReasLib.Optimization.Algorithms.TrustRegion.LinearConstraints
public import ReasLib.Optimization.Constraints.LinearProblem
import Mathlib.Tactic.Recall

noncomputable section

public section

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "EqualityPoint" => EuclideanSpace ℝ (Fin me)
local notation "InequalityPoint" => EuclideanSpace ℝ (Fin mi)
local notation "HessianMatrix" => Matrix (Fin n) (Fin n) ℝ
local notation "EqualityMatrix" => Matrix (Fin n) (Fin me) ℝ
local notation "InequalityMatrix" => Matrix (Fin n) (Fin mi) ℝ

-- Semantic recall: `lean_leansearch` surfaced only generic radius and norm APIs, not a reusable
-- owner for this linearly constrained trust-region method. This file therefore keeps the linear
-- constraint data, the `ℓ∞` radius test, the acceptance ratio, and the Step 2-5 transition
-- clauses explicit on a source-facing algorithm owner.

#check @_root_.LinearTrustRegionProblem

#check @_root_.LinearTrustRegionProblem.equalityValues

#check @_root_.LinearTrustRegionProblem.inequalityValues

#check @_root_.LinearTrustRegionProblem.feasibleSet

namespace LinearTrustRegionProblem

#check @_root_.LinearTrustRegionProblem.mem_feasibleSet_iff

end LinearTrustRegionProblem

/-- The source `ℓ∞` norm of a trust-region step in `ℝ^n`. -/
abbrev linftyPointNorm (x : Point) : ℝ :=
  EuclideanSpace.lInfNorm x

#print axioms LinearTrustRegionProblem.equalityValues
#print axioms LinearTrustRegionProblem.inequalityValues
#print axioms LinearTrustRegionProblem.feasibleSet
#print axioms linftyPointNorm

#check @_root_.LinearTrustRegionState

/-- A trust-region step `d` is feasible at `state` when the trial point `x_k + d` remains
feasible for `problem` and the source bound `‖d‖_∞ ≤ Delta_k` holds. -/
abbrev linearTrustRegionStageFeasible
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n) : Set (EuclideanSpace ℝ (Fin n)) :=
  LinearTrustRegion.feasibleSteps problem state

/-- A step belongs to `linearTrustRegionStageFeasible problem state` exactly when its trial point
is feasible and its `ℓ∞` norm stays below the current trust-region radius. -/
theorem mem_linearTrustRegionStageFeasible_iff
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (d : EuclideanSpace ℝ (Fin n)) :
    d ∈ linearTrustRegionStageFeasible problem state ↔
      state.iterate + d ∈ problem.feasibleSet ∧ linftyPointNorm d ≤ state.radius :=
  Iff.rfl

/-- The Step-2 trust-region model at `state`, with explicit first-order term `g_k` and Hessian
approximation `B_k`, is the quadratic model based at the current objective value
`f(x_k)`. -/
abbrev linearTrustRegionStageObjective
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (gradient : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) → ℝ :=
  LinearTrustRegion.model problem state gradient

#print axioms linearTrustRegionStageFeasible
#print axioms linearTrustRegionStageObjective

#check @_root_.LinearTrustRegionSubproblemSolution

namespace LinearTrustRegionSubproblemSolution

#check @_root_.LinearTrustRegionSubproblemSolution.direction_mem_stageFeasible
example {n me mi : ℕ}
    {problem : LinearTrustRegionProblem n me mi}
    {state : LinearTrustRegionState n}
    (subproblem : LinearTrustRegionSubproblemSolution problem state) :
    subproblem.direction ∈ linearTrustRegionStageFeasible problem state := by
  apply _root_.LinearTrustRegionSubproblemSolution.direction_mem_stageFeasible <;> assumption

end LinearTrustRegionSubproblemSolution

/-- The actual reduction in `(13.2.8)` is the decrease in the fixed problem objective obtained
by the Step-2 trial point `x_k + d_k`. -/
abbrev linearTrustRegionActualReduction
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n)) : ℝ :=
  LinearTrustRegion.actualReduction problem state direction

/-- The predicted reduction in `(13.2.8)` is the decrease of the current trust-region model from
the zero step to the chosen Step-2 direction `d_k`. -/
abbrev linearTrustRegionPredictedReduction
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (subproblem : LinearTrustRegionSubproblemSolution problem state) : ℝ :=
  LinearTrustRegion.predictedReduction problem state subproblem

#print axioms linearTrustRegionActualReduction
#print axioms linearTrustRegionPredictedReduction

/-- The Step-2 acceptance ratio `r_k` from `(13.2.8)` is the quotient of the actual reduction by
the predicted reduction for the chosen trust-region step `d_k`. -/
abbrev linearTrustRegionAcceptanceRatio
    {n me mi : ℕ}
    (problem : LinearTrustRegionProblem n me mi)
    (state : LinearTrustRegionState n)
    (subproblem : LinearTrustRegionSubproblemSolution problem state) : ℝ :=
  LinearTrustRegion.acceptanceRatio problem state subproblem

/-- The accepted next iterate `x_(k+1)` follows the source rule `x_(k+1) = x_k + d_k` when
`r_k > 0` and `x_(k+1) = x_k` otherwise. -/
abbrev linearTrustRegionNextIterate
    {n : ℕ}
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n))
    (ratio : ℝ) : EuclideanSpace ℝ (Fin n) :=
  LinearTrustRegion.nextIterate state direction ratio

/-- The Step-3/Step-4 radius update gives the next trust-region radius `Delta_(k+1)` using the
source thresholds `0.25`, `0.75`, and the `ℓ∞` boundary test `‖d_k‖_∞ < Delta_k`. -/
abbrev linearTrustRegionNextRadius
    {n : ℕ}
    (state : LinearTrustRegionState n)
    (direction : EuclideanSpace ℝ (Fin n))
    (ratio : ℝ) : ℝ :=
  LinearTrustRegion.nextRadius state direction ratio

#check @_root_.LinearTrustRegionMethod

namespace LinearTrustRegionMethod

/-- A linearly constrained trust-region method canonically coerces to its underlying problem. -/
instance instCoeLinearTrustRegionProblem :
    Coe (LinearTrustRegionMethod n me mi) (LinearTrustRegionProblem n me mi) where
  coe := LinearTrustRegionMethod.problem

#check @_root_.LinearTrustRegionMethod.stageSubproblem_direction_mem_stageFeasible
example (method : LinearTrustRegionMethod n me mi) (k : ℕ) :
    (method.stageSubproblem k).direction ∈
      linearTrustRegionStageFeasible method.problem (method.stageState k) := by
  apply _root_.LinearTrustRegionMethod.stageSubproblem_direction_mem_stageFeasible <;> assumption

recall _root_.LinearTrustRegionMethod.stageState_succ_iterate_eq (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    (method.stageState (k + 1)).iterate =
      linearTrustRegionNextIterate
        (method.stageState k)
        (method.stageSubproblem k).direction
        (linearTrustRegionAcceptanceRatio
          method.problem
          (method.stageState k)
          (method.stageSubproblem k))

#check @_root_.LinearTrustRegionMethod.stageState_succ_radius_eq
example (method : LinearTrustRegionMethod n me mi)
    (k : ℕ) (hk : method.active k) (hcontinue : ¬ method.stageStops k) :
    (method.stageState (k + 1)).radius =
      linearTrustRegionNextRadius
        (method.stageState k)
        (method.stageSubproblem k).direction
        (linearTrustRegionAcceptanceRatio
          method.problem
          (method.stageState k)
          (method.stageSubproblem k)) := by
  apply _root_.LinearTrustRegionMethod.stageState_succ_radius_eq <;> assumption

end LinearTrustRegionMethod

end
