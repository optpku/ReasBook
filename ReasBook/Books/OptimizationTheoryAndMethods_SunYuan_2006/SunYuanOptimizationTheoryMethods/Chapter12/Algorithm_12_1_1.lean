/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import ReasLib.Optimization.EqualityConstrained.LagrangeNewton

noncomputable section

/-- The Euclidean primal space `ℝ^n` used in the Chapter 12 specialization of
Algorithm 12.1.1. -/
abbrev LagrangeNewtonPoint (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The Euclidean multiplier space `ℝ^m` used in the Chapter 12 specialization of
Algorithm 12.1.1. -/
abbrev LagrangeNewtonMultiplier (m : ℕ) := EuclideanSpace ℝ (Fin m)

-- Semantic recall: `lean_leansearch` did not surface a canonical mathlib/project owner for the
-- SQP Lagrange-Newton loop in this item. The source-facing owner therefore stays local to this
-- file, but its core API is lifted from the coordinate model `ℝ^n × ℝ^m` to abstract primal
-- and multiplier `ℝ`-modules. The Euclidean Chapter 12 specialization is recovered by
-- `LagrangeNewtonPoint n` and `LagrangeNewtonMultiplier m`.

#check @_root_.lagrangeNewtonStepSize

#check @_root_.lagrangeNewtonStepSize_eq

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [Module ℝ Point]
variable [AddCommGroup Multiplier] [Module ℝ Multiplier]

#check @_root_.lagrangeNewtonTrialPoint

#check @_root_.lagrangeNewtonTrialPoint_eq

#check @_root_.lagrangeNewtonTrialMultiplier

#check @_root_.lagrangeNewtonTrialMultiplier_eq

#check @_root_.lagrangeNewtonSufficientDecrease

#check @_root_.lagrangeNewtonSufficientDecrease_iff

#check @_root_.IsLagrangeNewtonAcceptedStep

#check @_root_.isLagrangeNewtonAcceptedStep_iff

#check @_root_.lagrangeNewtonStepUpdate

#check @_root_.lagrangeNewtonStepUpdate_iff

end

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [AddCommGroup Multiplier]

#check @_root_.solvesLagrangeNewtonDirectionEquation

#check @_root_.solvesLagrangeNewtonDirectionEquation_iff

end

section

variable {Point Multiplier : Type*}
variable [AddCommGroup Point] [Module ℝ Point]
variable [AddCommGroup Multiplier] [Module ℝ Multiplier]

#check @_root_.LagrangeNewtonMethod

/-- A `LagrangeNewtonMethod` coerces to its primal iterate sequence `k ↦ x_k`. -/
instance :
    CoeFun (LagrangeNewtonMethod Point Multiplier) (fun _ ↦ ℕ → Point) where
  coe method := method.iterate

namespace LagrangeNewtonMethod

#check @_root_.LagrangeNewtonMethod.primalDualIterate

#check @_root_.LagrangeNewtonMethod.primalDualIterate_eq

#check @_root_.LagrangeNewtonMethod.stepSizeAt

#check @_root_.LagrangeNewtonMethod.stepSizeAt_eq

#check @_root_.LagrangeNewtonMethod.terminatedAt

#check @_root_.LagrangeNewtonMethod.terminatedAt_iff

#check @_root_.LagrangeNewtonMethod.solvesDirectionEquationAt

#check @_root_.LagrangeNewtonMethod.solvesDirectionEquationAt_iff

#check @_root_.LagrangeNewtonMethod.acceptedStepAt

#check @_root_.LagrangeNewtonMethod.acceptedStepAt_iff

#check @_root_.LagrangeNewtonMethod.directionsSolveEquation_at

#check @_root_.LagrangeNewtonMethod.acceptedStepAt_of_not_terminated

#check @_root_.LagrangeNewtonMethod.sufficientDecrease_at

#check @_root_.LagrangeNewtonMethod.minimal_quarteringCount

#check @_root_.LagrangeNewtonMethod.stepUpdate_at

#check @_root_.LagrangeNewtonMethod.iterate_succ_eq_trialPoint

#check @_root_.LagrangeNewtonMethod.multiplier_succ_eq_trialMultiplier

end LagrangeNewtonMethod

end

#print axioms lagrangeNewtonStepSize
#print axioms lagrangeNewtonTrialPoint
#print axioms lagrangeNewtonTrialMultiplier
