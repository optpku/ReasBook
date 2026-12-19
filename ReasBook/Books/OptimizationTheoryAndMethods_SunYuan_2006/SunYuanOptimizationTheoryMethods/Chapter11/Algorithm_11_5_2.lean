/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import ReasLib.Optimization.LineSearch.Quartering
import ReasLib.Optimization.EqualityConstrained.QuarteringSearch
import ReasLib.Optimization.Constraints.LinearEquality

noncomputable section

section

open Matrix

variable {ambientDim constraintDim : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin ambientDim)
local notation "ConstraintPoint" => EuclideanSpace ℝ (Fin constraintDim)
local notation "ConstraintMatrix" => Matrix (Fin ambientDim) (Fin constraintDim) ℝ

-- Semantic recall: `lean_leansearch` did not surface a canonical mathlib owner for this
-- quartering line-search loop. Following nearby Chapter 11 algorithm files, the public surface
-- keeps the stagewise trial map `x_k(α)`, the Step `(11.5.13)` acceptance predicate, and the
-- accepted quartering count explicit.

#check @_root_.linearlyConstrainedFeasibleSet

#check @_root_.mem_linearlyConstrainedFeasibleSet_iff

#check @_root_.linearlyConstrainedQuarteringTrialSeed

#check @_root_.linearlyConstrainedQuarteringTrialSeed_eq

#check @_root_.linearlyConstrainedQuarteringTrialStep

#check @_root_.linearlyConstrainedQuarteringTrialStep_eq

#check @_root_.IsLinearlyConstrainedQuarteringAcceptedStep

#check @_root_.isLinearlyConstrainedQuarteringAcceptedStep_iff

#check @_root_.LinearlyConstrainedQuarteringSearchMethod

namespace LinearlyConstrainedQuarteringSearchMethod

variable {ambientDim constraintDim : ℕ}

/-- A linearly constrained quartering search method can be evaluated at stage `k` as its
iterate `x_k`. -/
instance :
    CoeFun (LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim)
      (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin ambientDim)) where
  coe method := method.iterate

/-- Evaluating `method` as a function returns its iterate sequence. -/
theorem coe_apply
    (method : LinearlyConstrainedQuarteringSearchMethod ambientDim constraintDim) (k : ℕ) :
    method k = method.iterate k :=
  rfl

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptsAt

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptsAt_iff

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt_iff_acceptsAt

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedAt_iff

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.trialSeedAt

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.trialSeedAt_eq

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.trialStepAt

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.trialStepAt_eq

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.feasibleSet

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.feasibleSet_eq

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.mem_feasibleSet_iff

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.initialPoint_mem_feasibleSet

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.iterate_one_eq_initialPoint

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.trialPoint_zero_eq_iterate

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.acceptedStep_spec

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.stepSize_eq_trialStep

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.stepSize_accepted

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.minimal_quarteringCount

#check @_root_.LinearlyConstrainedQuarteringSearchMethod.iterate_succ_eq_trialPoint

end LinearlyConstrainedQuarteringSearchMethod

#print axioms linearlyConstrainedQuarteringTrialSeed
#print axioms linearlyConstrainedQuarteringTrialStep
#print axioms linearlyConstrainedFeasibleSet

end
