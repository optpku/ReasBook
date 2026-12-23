/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter11.Definition_11_2_extra_1
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Run
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Trial
import ReasLib.Optimization.EqualityConstrained.GeneralizedReducedGradient.Method

noncomputable section

open Filter
open scoped Matrix.Norms.Frobenius

section Chapter11Algorithm1131

variable {basicDim nonbasicDim : ℕ}

local notation "BasicPoint" => EuclideanSpace ℝ (Fin basicDim)
local notation "NonbasicPoint" => EuclideanSpace ℝ (Fin nonbasicDim)
local notation "Point" => BasicPoint × NonbasicPoint

-- Semantic recall: `lean_leansearch` surfaced no reusable mathlib owner for the generalized
-- reduced-gradient method. Following the neighboring Chapter 11 algorithm files, this item is
-- formalized as explicit split-coordinate iteration data with concrete Step 4 and Step 5 updates.

#check @_root_.generalizedReducedGradientTrialStepSize

#check @_root_.generalizedReducedGradientTrialNonbasic

#check @_root_.generalizedReducedGradientCorrection

#check @_root_.generalizedReducedGradientTrialPoint

#check @_root_.generalizedReducedGradientResidualAccepts

#check @_root_.generalizedReducedGradientObjectiveAccepts

#check @_root_.GeneralizedReducedGradientStepTwoSpec

#check @_root_.generalizedReducedGradientStepTwoSpec_iff

#check @_root_.GeneralizedReducedGradientEarlierBacktrackRejection

#check @_root_.generalizedReducedGradientTrialNonbasicAt

#check @_root_.generalizedReducedGradientTrialBasicAt

#check @_root_.generalizedReducedGradientTrialPointAt

#check @_root_.generalizedReducedGradientResidualAcceptsAt

#check @_root_.generalizedReducedGradientObjectiveAcceptsAt

#check @_root_.generalizedReducedGradientFirstResidualAcceptedCorrectionAux

#check @_root_.generalizedReducedGradientFirstResidualAcceptedCorrection

#check @_root_.generalizedReducedGradientAcceptedCorrectionAt

#check @_root_.firstResidualAcceptedCorrectionAux_eq_some_implies_residualAcceptsAt

#check @_root_.firstResidualAcceptedCorrection_eq_some_implies_residualAcceptsAt

#check @_root_.acceptedCorrectionAt_eq_some_implies_tests

#check @_root_.generalizedReducedGradientStageTrialNonbasic

#check @_root_.generalizedReducedGradientStageTrialBasic

#check @_root_.generalizedReducedGradientStageTrialPoint

#check @_root_.generalizedReducedGradientStageFirstResidualAcceptedCorrection

#check @_root_.generalizedReducedGradientStageAcceptedCorrectionAt

#check @_root_.GeneralizedReducedGradientMethod

namespace GeneralizedReducedGradientMethod

local notation "Method" =>
  @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim

#check @_root_.GeneralizedReducedGradientMethod.trialNonbasic

#check @_root_.GeneralizedReducedGradientMethod.trialBasic

#check @_root_.GeneralizedReducedGradientMethod.trialPoint

#check @_root_.GeneralizedReducedGradientMethod.firstResidualAcceptedCorrection

#check @_root_.GeneralizedReducedGradientMethod.acceptedCorrectionAt

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialStepSize

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialPoint

#check @_root_.GeneralizedReducedGradientMethod.acceptedCorrection_spec

/-- `method` can be evaluated as its iterate sequence `x_k`. -/
instance : CoeFun Method (fun _ ↦ ℕ → Point) where
  coe method := method.iterate

/-- Evaluating `method` as a function returns its iterate sequence. -/
theorem coe_apply (method : Method) (k : ℕ) :
    method k = method.iterate k := by
  -- Coercing `method` to a function exposes its iterate sequence.
  rfl

#check @_root_.GeneralizedReducedGradientMethod.iterate_one

#check @_root_.GeneralizedReducedGradientMethod.iterate_one_mem_feasibleSet

#check @_root_.GeneralizedReducedGradientMethod.terminatedAt

#check @_root_.GeneralizedReducedGradientMethod.terminatedAt_iff

#check @_root_.GeneralizedReducedGradientMethod.active_succ_iff_not_terminatedAt

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialStepSize_pos

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialPoint_residual_small

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialPoint_objectiveDecrease

#check @_root_.GeneralizedReducedGradientMethod.acceptedTrialPoint_mem_feasibleSet

/-- If the Step 3 stopping test already holds at an active stage `k`, the algorithm does not
continue to stage `k + 1`. -/
theorem nextState_eq_self_of_terminatedAtState
    (method : Method)
    {k : ℕ}
    (hk : 1 ≤ k)
    (_hactive : method.active k)
    (hstop : method.terminatedAt k) :
    ¬ method.active (k + 1) := by
  -- A terminated active stage cannot satisfy the continuation criterion.
  intro hnext
  exact ((method.active_succ_iff_not_terminatedAt hk).1 hnext).2 hstop

/-- If the Step 3 stopping test fails and the algorithm continues, then the next iterate
`x_(k + 1)` is the accepted Step 4/Step 5 trial point. -/
theorem nextState_eq_acceptedTrialPoint_of_not_terminatedAtState
    (method : Method)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hnext : method.active (k + 1)) :
    method.iterate (k + 1) = method.acceptedTrialPoint k := by
  -- The recorded next iterate is the accepted Step 4/Step 5 trial point.
  simpa [acceptedTrialPoint, trialPoint] using
    method.iterate_succ_eq_acceptedTrialPoint k hk hnext

end GeneralizedReducedGradientMethod

#check @_root_.GeneralizedReducedGradientRun

/-- A generalized reduced-gradient run together with the accepted Step 4/Step 5 trial point and
accepted Step 6 steplength at each continuing stage. This owner keeps the accepted objects
themselves together with the residual-small and objective-decrease conditions that make them the
accepted Step 5/Step 7 outputs, rather than the bookkeeping counters used to generate them. -/
local notation "BaseRun" =>
  @_root_.GeneralizedReducedGradientRun basicDim nonbasicDim

#check @_root_.GeneralizedReducedGradientAcceptedStepRun

namespace GeneralizedReducedGradientRun

local notation "Run" =>
  @_root_.GeneralizedReducedGradientRun basicDim nonbasicDim

#check @_root_.GeneralizedReducedGradientRun.uniformlyBoundedBasicJacobianInverse

#check @_root_.GeneralizedReducedGradientRun.initialStepSizeLowerBoundByReducedGradient

#check @_root_.GeneralizedReducedGradientRun.initialStepSizeOverReducedGradientNormPartialSumsDiverge

end GeneralizedReducedGradientRun

namespace GeneralizedReducedGradientMethod

local notation "Method" =>
  @_root_.GeneralizedReducedGradientMethod basicDim nonbasicDim
local notation "Run" =>
  @_root_.GeneralizedReducedGradientRun basicDim nonbasicDim
local notation "AcceptedStepRun" =>
  @_root_.GeneralizedReducedGradientAcceptedStepRun basicDim nonbasicDim

#check @_root_.GeneralizedReducedGradientMethod.toRun

#check @_root_.GeneralizedReducedGradientMethod.toAcceptedStepRun

end GeneralizedReducedGradientMethod

end Chapter11Algorithm1131
