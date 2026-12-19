/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter10.Definition_10_3_extra_1
import ReasLib.Optimization.Constraints.InteriorPoint.Iteration

noncomputable section

section

-- Domain sampling:
-- * `InteriorPointPenaltyProblem` in `Definition_10_3_extra_1` is the Chapter 10 owner for the
--   objective, constraints, strict-feasible region, barrier sum, and penalty function.
-- * `IsMinOn` remains the canonical mathlib minimizer surface for the stage subproblems.
-- * nearby Chapter 10 method declarations use binder-first stage fields over generic ambient
--   owners rather than coordinate-specific wrappers.
-- This algorithm is therefore kept at the source-facing method layer, but its penalty-problem
-- API is reused through the inherited owner instead of duplicated locally.

variable {Point : Type*} {ι : Type*} [Fintype ι]

#check @_root_.InteriorPointPenaltyFunctionMethod

namespace InteriorPointPenaltyFunctionMethod

#check @_root_.InteriorPointPenaltyFunctionMethod.barrierBudgetAt

#check @_root_.InteriorPointPenaltyFunctionMethod.barrierBudgetAt_eq

#check @_root_.InteriorPointPenaltyFunctionMethod.terminatedAt

#check @_root_.InteriorPointPenaltyFunctionMethod.terminatedAt_iff_barrierBudgetAt_le

#check @_root_.InteriorPointPenaltyFunctionMethod.terminatedAt_iff

#check @_root_.InteriorPointPenaltyFunctionMethod.active_succ_iff_not_terminatedAt

#check @_root_.InteriorPointPenaltyFunctionMethod.active_of_active_succ

#check @_root_.InteriorPointPenaltyFunctionMethod.iterate_succ_eq_subproblemSolution

#check @_root_.InteriorPointPenaltyFunctionMethod.subproblemSolution_isMinimizer

#check @_root_.InteriorPointPenaltyFunctionMethod.penaltyParameter_update_eq

end InteriorPointPenaltyFunctionMethod

end
