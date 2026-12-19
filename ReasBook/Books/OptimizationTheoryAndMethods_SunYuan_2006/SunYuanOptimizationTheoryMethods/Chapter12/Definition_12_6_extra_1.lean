/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_3_2
import ReasLib.Optimization.EqualityConstrained.SecondOrderCorrection

noncomputable section

section

open Asymptotics Filter

-- The source-facing 12.6 correction-step surface is expressed with the chapter's canonical SQP
-- subproblem owners from `Assumption_12_3_2`, while the asymptotic pieces use the canonical
-- mathlib owners `Asymptotics.IsBigO` and `Filter.Eventually`.

section Step

variable {Point : Type*}
variable [NormedAddCommGroup Point]

#check @_root_.IsSecondOrderCorrectionStep

#check @_root_.isSecondOrderCorrectionStep_iff

#check @_root_.isSecondOrderCorrectionStep_iff_exists_eventually

end Step

section Objective

variable {Point : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point]

#check @_root_.secondOrderCorrectionObjective

#check @_root_.secondOrderCorrectionObjective_eq

end Objective

section Subproblem

variable {Point Multiplier : Type*}
variable [NormedAddCommGroup Point] [InnerProductSpace ℝ Point] [CompleteSpace Point]
variable [NormedAddCommGroup Multiplier] [InnerProductSpace ℝ Multiplier]
  [CompleteSpace Multiplier]

#check @_root_.IsSecondOrderCorrectionSubproblemSolution

#check @_root_.isSecondOrderCorrectionSubproblemSolution_iff

#check @_root_.IsSecondOrderCorrectionSubproblemSolution.feasible

#check @_root_.IsSecondOrderCorrectionSubproblemSolution.objective_le

-- The book derives the multiplier equations only after extra convergence and second-order
-- hypotheses, so this file keeps `(12.6.6)`-`(12.6.9)` as an explicit predicate on the equations
-- themselves rather than as a stronger existence theorem.

#check @_root_.satisfiesSecondOrderCorrectionMultiplierEquations

#check @_root_.satisfiesSecondOrderCorrectionMultiplierEquations_iff

#check @_root_.satisfiesSecondOrderCorrectionMultiplierEquations_baseFeasibility

#check @_root_.satisfiesSecondOrderCorrectionMultiplierEquations_correctionFeasibility

#check @_root_.projectedSecondOrderCorrection_eq_zero_of_multiplierEquations

end Subproblem

#print axioms IsSecondOrderCorrectionStep
#print axioms sqpSubproblemObjective
#print axioms isSqpSubproblemSolution
#print axioms secondOrderCorrectionObjective
#print axioms IsSecondOrderCorrectionSubproblemSolution
#print axioms satisfiesSecondOrderCorrectionMultiplierEquations

end
