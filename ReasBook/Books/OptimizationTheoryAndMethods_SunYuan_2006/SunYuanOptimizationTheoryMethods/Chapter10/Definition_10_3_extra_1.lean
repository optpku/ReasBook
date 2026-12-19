/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_1_extra_1
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Filter.Extr
import ReasLib.Optimization.Constraints.InteriorPoint

noncomputable section

section Chapter10Definition103Extra1

open scoped BigOperators

-- Domain sampling:
-- * `StandardPenaltyProblem` in `Definition_10_1_extra_1` is the chapter's canonical owner for
--   objective/constraint/feasible-set data.
-- * `PenaltyFunction` in the same file keeps penalty-specific data separate from that owner.
-- * `InteriorPointPenaltyFunctionMethod` in `Algorithm_10_3_3` uses the same strict-feasibility
--   and barrier-penalty surfaces downstream.
-- This file therefore keeps only the barrier-specific source data in the owner, exposes the
-- intrinsic strict-feasible and penalty-function API generically over a decision type and finite
-- constraint index type, and adds a thin bridge back to the chapter's concrete
-- `StandardPenaltyProblem` surface when the ambient space is `EuclideanSpace ℝ (Fin n)`.

variable {Point : Type*} {ι : Type*} [Fintype ι]

#check @_root_.InteriorPointPenaltyProblem

namespace InteriorPointPenaltyProblem

#check @_root_.InteriorPointPenaltyProblem.feasibleSet

/-- Feasibility in `problem` is membership in `problem.feasibleSet`. -/
instance : Membership Point (InteriorPointPenaltyProblem Point ι) where
  mem problem x := x ∈ problem.feasibleSet

#check @_root_.InteriorPointPenaltyProblem.strictFeasibleSet

#check @_root_.InteriorPointPenaltyProblem.mem_feasibleSet_iff

#check @_root_.InteriorPointPenaltyProblem.mem_strictFeasibleSet_iff

#check @_root_.InteriorPointPenaltyProblem.strictFeasibleSet_subset_feasibleSet

#check @_root_.InteriorPointPenaltyProblem.barrierSum

#check @_root_.InteriorPointPenaltyProblem.barrierSum_apply

#check @_root_.InteriorPointPenaltyProblem.penaltyFunction

#check @_root_.InteriorPointPenaltyProblem.penaltyFunction_apply

#check @_root_.InteriorPointPenaltyProblem.HasPositiveBarrierValues

#check @_root_.InteriorPointPenaltyProblem.hasPositiveBarrierValues_iff

/- For a positive barrier parameter `σ`, the source subproblem is stated directly on the
canonical mathlib minimizer surface
`IsMinOn (problem.penaltyFunction σ) problem.strictFeasibleSet xσ`. -/

section StandardPenaltyBridge

variable {n m : ℕ}

local notation "EuclideanPoint" => EuclideanSpace ℝ (Fin n)

/-- Forgetting the barrier data turns an interior-point penalty problem on `ℝ^n` with `m`
inequality constraints into the chapter's standard constrained problem with no equality
constraints. -/
def toStandardPenaltyProblem
    (problem : InteriorPointPenaltyProblem EuclideanPoint (Fin m)) :
    StandardPenaltyProblem n m where
  eqCount := 0
  eqCount_le := Nat.zero_le m
  objective := problem.objective
  constraint := problem.constraint

/-- The chapter's feasible-set surface for `problem.toStandardPenaltyProblem` agrees with the
weak-inequality feasible set already attached to `problem`. -/
theorem toStandardPenaltyProblem_feasibleSet
    (problem : InteriorPointPenaltyProblem EuclideanPoint (Fin m)) :
    problem.toStandardPenaltyProblem.feasibleSet = problem.feasibleSet := by
  ext x
  simp [toStandardPenaltyProblem, StandardPenaltyProblem.feasibleSet, feasibleSet]

/-- Feasibility in `problem.toStandardPenaltyProblem` is exactly weak feasibility for `problem`. -/
theorem mem_toStandardPenaltyProblem_iff
    (problem : InteriorPointPenaltyProblem EuclideanPoint (Fin m)) (x : EuclideanPoint) :
    x ∈ problem.toStandardPenaltyProblem ↔ x ∈ problem := by
  change x ∈ problem.toStandardPenaltyProblem.feasibleSet ↔ x ∈ problem.feasibleSet
  simp [toStandardPenaltyProblem_feasibleSet]

end StandardPenaltyBridge

end InteriorPointPenaltyProblem

#print axioms InteriorPointPenaltyProblem.feasibleSet
#print axioms InteriorPointPenaltyProblem.penaltyFunction

end Chapter10Definition103Extra1
