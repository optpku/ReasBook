/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_2_extra_1
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import ReasLib.Optimization.Algorithms.SQP.PowellYuan
import Mathlib.Tactic.Recall

noncomputable section

section

variable {n me mi : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

-- Domain sampling for this refine pass:
-- * primary domain: Chapter 12 Powell-Yuan SQP line search and stage updates;
-- * inspected project owners:
--   `WilsonHanPowellSubproblem.IsSearchDirection` in `Definition_12_2_extra_1` for the
--   canonical Step-2 SQP search-direction surface,
--   `StandardPenaltyProblem.nonsmoothExactPenalty` in `Chapter10.Definition_10_6_extra_1` as the
--   chapter's penalty owner reused by the Section 12.7 analysis, and
--   `IsOneSidedDescentDirection` in `Lemma_12_2_1` as the line-search-side predicate layer;
-- * source-facing layer kept here: the Powell-Yuan algorithm data with its recorded initial
--   point, initial penalty parameter, Hessian approximation, and Step-4 update rule;
-- * primitive data vs. derived API: the Step-2 SQP subproblem is primitive through the chapter
--   owner `WilsonHanPowellSubproblem`, while the Step-3 acceptance predicate remains local here
--   because the later Section 12.7 theory files already import this algorithm file.

#check @_root_.powellYuanTrialPoint

#check @_root_.powellYuanTrialPoint_eq

/-- The Step-3 sufficient-decrease test `(12.7.8)` for the stage merit model `Φ`, namely
`Φ(β) ≤ Φ(0) + μ β Φ'(0)`. -/
def powellYuanSufficientDecrease
    (Φ : ℝ → ℝ) (phiDerivAtZero μ β : ℝ) : Prop :=
  Φ β ≤ Φ 0 + μ * β * phiDerivAtZero

/-- Unfolding `powellYuanSufficientDecrease Φ phiDerivAtZero μ β` gives the source inequality
`Φ(β) ≤ Φ(0) + μ β Φ'(0)`. -/
theorem powellYuanSufficientDecrease_iff
    (Φ : ℝ → ℝ) (phiDerivAtZero μ β : ℝ) :
    powellYuanSufficientDecrease Φ phiDerivAtZero μ β ↔
      Φ β ≤ Φ 0 + μ * β * phiDerivAtZero :=
  Iff.rfl

/-- A new trial steplength `βNext` belongs to the Step-3 backtracking interval
`[β₁, β₂] βPrev`, i.e. to `[β₁ * βPrev, β₂ * βPrev]`. -/
def powellYuanBacktrackingInterval
    (β₁ β₂ βPrev βNext : ℝ) : Prop :=
  βNext ∈ Set.Icc (β₁ * βPrev) (β₂ * βPrev)

/-- Unfolding `powellYuanBacktrackingInterval β₁ β₂ βPrev βNext` gives the source interval
condition `βNext ∈ [β₁ * βPrev, β₂ * βPrev]`. -/
theorem powellYuanBacktrackingInterval_iff
    (β₁ β₂ βPrev βNext : ℝ) :
    powellYuanBacktrackingInterval β₁ β₂ βPrev βNext ↔
      βNext ∈ Set.Icc (β₁ * βPrev) (β₂ * βPrev) :=
  Iff.rfl

/-- `IsPowellYuanAcceptedInnerLoop β₁ β₂ μ Φ phiDerivAtZero sigmaCondition beta sigma i`
means that the Step-3 inner loop starts from `βₖ,0 = 1`, chooses `σₖ,j` satisfying `(12.7.7)`
for every attempted index `j ≤ i`, rejects all earlier trial pairs `(σₖ,j, βₖ,j)` with
`j < i`, updates each later `βₖ,j+1` inside `[β₁, β₂] βₖ,j`, and accepts the index `i`
because `(12.7.8)` holds there. -/
def IsPowellYuanAcceptedInnerLoop
    (β₁ β₂ μ : ℝ)
    (Φ : ℕ → ℝ → ℝ)
    (phiDerivAtZero : ℕ → ℝ)
    (sigmaCondition : ℕ → ℝ → Prop)
    (beta sigma : ℕ → ℝ)
    (acceptedIndex : ℕ) : Prop :=
  beta 0 = 1 ∧
    sigmaCondition acceptedIndex (sigma acceptedIndex) ∧
    powellYuanSufficientDecrease
      (Φ acceptedIndex)
      (phiDerivAtZero acceptedIndex)
      μ
      (beta acceptedIndex) ∧
    (∀ j : ℕ, j < acceptedIndex →
      sigmaCondition j (sigma j) ∧
        ¬ powellYuanSufficientDecrease
          (Φ j)
          (phiDerivAtZero j)
          μ
          (beta j)) ∧
    ∀ j : ℕ, j < acceptedIndex →
      powellYuanBacktrackingInterval β₁ β₂ (beta j) (beta (j + 1))

/-- Unfolding `IsPowellYuanAcceptedInnerLoop` gives the source Step-3 initialization
`βₖ,0 = 1`, admissible `σₖ,j`, rejection of the earlier trial indices, and the accepted
index where `(12.7.8)` holds. -/
theorem isPowellYuanAcceptedInnerLoop_iff
    (β₁ β₂ μ : ℝ)
    (Φ : ℕ → ℝ → ℝ)
    (phiDerivAtZero : ℕ → ℝ)
    (sigmaCondition : ℕ → ℝ → Prop)
    (beta sigma : ℕ → ℝ)
    (acceptedIndex : ℕ) :
    IsPowellYuanAcceptedInnerLoop
        β₁ β₂ μ Φ phiDerivAtZero sigmaCondition beta sigma acceptedIndex ↔
      beta 0 = 1 ∧
        sigmaCondition acceptedIndex (sigma acceptedIndex) ∧
        powellYuanSufficientDecrease
          (Φ acceptedIndex)
          (phiDerivAtZero acceptedIndex)
          μ
          (beta acceptedIndex) ∧
        (∀ j : ℕ, j < acceptedIndex →
          sigmaCondition j (sigma j) ∧
            ¬ powellYuanSufficientDecrease
              (Φ j)
              (phiDerivAtZero j)
              μ
              (beta j)) ∧
        ∀ j : ℕ, j < acceptedIndex →
          powellYuanBacktrackingInterval β₁ β₂ (beta j) (beta (j + 1)) :=
  Iff.rfl

#check @_root_.powellYuanStepUpdate

#check @_root_.powellYuanStepUpdate_iff

#check @_root_.PowellYuanMethod

namespace PowellYuanMethod

/-- A `PowellYuanMethod` coerces to its recorded iterate sequence `k ↦ x_k`. -/
instance : CoeFun (PowellYuanMethod n me mi) (fun _ ↦ ℕ → EuclideanSpace ℝ (Fin n)) where
  coe method := method.iterate

#check @_root_.PowellYuanMethod.stepSizeAt

#check @_root_.PowellYuanMethod.stepSizeAt_eq

#check @_root_.PowellYuanMethod.acceptedPenaltyParameter

#check @_root_.PowellYuanMethod.acceptedPenaltyParameter_eq

#check @_root_.PowellYuanMethod.hessianOperator

#check @_root_.PowellYuanMethod.hessianOperator_eq

#check @_root_.PowellYuanMethod.terminatedAt

#check @_root_.PowellYuanMethod.terminatedAt_iff

#check @_root_.PowellYuanMethod.phiHasDerivAtZero_at

#check @_root_.PowellYuanMethod.phiDerivAtZero_eq_deriv

#check @_root_.PowellYuanMethod.acceptedInnerLoopAt

recall _root_.PowellYuanMethod.acceptedInnerLoopAt_iff (method : PowellYuanMethod n me mi) (k : ℕ) :
    method.acceptedInnerLoopAt k ↔
      IsPowellYuanAcceptedInnerLoop
        method.beta₁
        method.beta₂
        method.μ
        (method.phi k)
        (method.phiDerivAtZero k)
        (method.sigmaCondition k)
        (method.beta k)
        (method.sigma k)
        (method.acceptedInnerIndex k)

recall _root_.PowellYuanMethod.direction_solution_at (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k) :
    WilsonHanPowellSubproblem.IsSearchDirection (method.sqpSubproblem k) (method.searchDirection k)

#check @_root_.PowellYuanMethod.acceptedInnerLoopAt_of_not_terminated

#check @_root_.PowellYuanMethod.beta_zero_at

#check @_root_.PowellYuanMethod.acceptedSigmaCondition_at

recall _root_.PowellYuanMethod.sufficientDecrease_at (method : PowellYuanMethod n me mi) {k : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) :
    powellYuanSufficientDecrease
      (method.phi k (method.acceptedInnerIndex k))
      (method.phiDerivAtZero k (method.acceptedInnerIndex k))
      method.μ
      (method.stepSizeAt k)

recall _root_.PowellYuanMethod.rejectedBeforeAccepted_at (method : PowellYuanMethod n me mi) {k j : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) (hj : j < method.acceptedInnerIndex k) :
    method.sigmaCondition k j (method.sigma k j) ∧
      ¬ powellYuanSufficientDecrease
        (method.phi k j)
        (method.phiDerivAtZero k j)
        method.μ
        (method.beta k j)

recall _root_.PowellYuanMethod.backtrackingInterval_at (method : PowellYuanMethod n me mi) {k j : ℕ} (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k) (hj : j < method.acceptedInnerIndex k) :
    powellYuanBacktrackingInterval
      method.beta₁
      method.beta₂
      (method.beta k j)
      (method.beta k (j + 1))

#check @_root_.PowellYuanMethod.stepUpdateAt

#check @_root_.PowellYuanMethod.stepUpdateAt_iff

#check @_root_.PowellYuanMethod.stepUpdateAt_of_not_terminated

#check @_root_.PowellYuanMethod.iterate_succ_eq_trialPoint

#check @_root_.PowellYuanMethod.sigmaStart_succ_eq_sigma

#check @_root_.PowellYuanMethod.hessianApproximation_succ_spec

end PowellYuanMethod

#check @_root_.SmoothExactPenaltyMethod

namespace SmoothExactPenaltyMethod

#check @_root_.SmoothExactPenaltyMethod.stageFeasible

#check @_root_.SmoothExactPenaltyMethod.stageFeasible_iff

end SmoothExactPenaltyMethod

end
