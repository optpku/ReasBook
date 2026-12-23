/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import ReasLib.Optimization.EqualityConstrained.SQP

noncomputable section

section

-- Semantic recall: `lean_leansearch` surfaced the Hilbert-space adjoint API
-- `ContinuousLinearMap.adjoint`, but no existing project owner for this exact SQP subproblem.
-- This file therefore keeps the quadratic objective, the linearized equality constraints, and
-- the eventual subproblem assumption explicit at the source-facing level.

section Objective

variable {Point : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

#check @_root_.sqpSubproblemObjective

/-- Unfolding `sqpSubproblemObjective g B d` gives the source quadratic model. -/
theorem sqpSubproblemObjective_eq
    (g : Point) (B : Point →L[ℝ] Point) (d : Point) :
    sqpSubproblemObjective g B d =
      inner ℝ g d + (1 / 2 : ℝ) * inner ℝ d (B d) :=
  rfl

end Objective

section Constraints

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

#check @_root_.satisfiesSqpLinearizedConstraints

#check @_root_.satisfiesSqpLinearizedConstraints_iff

#check @_root_.isSqpSubproblemSolution

#check @_root_.isSqpSubproblemSolution_iff

#check @_root_.isSqpSubproblemSolution.feasible

#check @_root_.isSqpSubproblemSolution.objective_le

#check @_root_.satisfiesEventualSqpSubproblemAssumption

#check @_root_.satisfiesEventualSqpSubproblemAssumption_iff

#check @_root_.satisfiesEventualSqpSubproblemAssumption.eventually

#check @_root_.satisfiesEventualSqpSubproblemAssumption_iff_eventually

end Constraints

end
