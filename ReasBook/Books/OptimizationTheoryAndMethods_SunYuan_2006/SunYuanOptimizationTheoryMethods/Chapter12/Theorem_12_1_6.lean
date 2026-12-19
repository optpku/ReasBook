/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_1_5
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_1_4

noncomputable section

open Filter
open scoped BigOperators

section

variable {n m : ℕ}

local notation "Point" => LagrangeNewtonPoint n
local notation "Multiplier" => LagrangeNewtonMultiplier m
local notation "Method" => _root_.LagrangeNewtonMethod Point Multiplier

-- Domain sampling:
-- * primary domain: local asymptotic convergence rates for the equality-constrained
--   Lagrange-Newton iterate sequence
-- * inspected owner declarations in the minimal semantic closure:
--   - `HasSuperlinearConvergenceTo`
--   - `HasQuadraticConvergenceTo`
--   - `lagrangeNewtonMethod_primalDualIterate_hasQuadraticConvergenceTo`
--   - `lagrangeNewtonMethod_primalDualError_isBigO_square`
-- * best owner abstraction:
--   `EqualityConstrainedProblem` owns the fixed optimization data,
--   `LagrangeNewtonMethod` owns the generated sequence, and the Chapter 03 convergence owner
--   `HasSuperlinearConvergenceTo` is the canonical public home for Theorem 12.1.6 (1)
-- * source/core/bridge triage:
--   - source-facing layer: the textbook higher-order error product formula `(12.1.41)`
--   - core/canonical layer: `HasSuperlinearConvergenceTo method.sourceIterate xStar`
--   - bridge/view layer: the raw little-`o` error formula for part `(1)`
-- * primitive data vs derived API:
--   - primitive data here are exactly the Theorem 12.1.4 hypotheses on
--     `problem`, `method`, `xStar`, and `lambdaStar`
--   - derived API here are the superlinear-convergence owner and its source-formula
--     companions; this file keeps no second local convergence package

section Theorem1216

variable (problem : EqualityConstrainedProblem n m) (method : _root_.LagrangeNewtonMethod (LagrangeNewtonPoint n) (LagrangeNewtonMultiplier m))
variable (xStar : LagrangeNewtonPoint n) (lambdaStar : LagrangeNewtonMultiplier m)
variable
  (hRegular : method.HasRegularSubsequence problem)
  (hMethod :
    method.IsFor problem (fun x lam ↦ hessianMatrixAt (fun y ↦ problem.lagrangian y lam) x))
  (hObjectiveContDiffOn :
    ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.objective s)
  (hConstraintContDiffOn :
    ∃ s : Set (LagrangeNewtonPoint n), s ∈ nhds xStar ∧ ContDiffOn ℝ 3 problem.constraintVector s)
  (hIterateTendsto : Tendsto method.sourceIterate atTop (nhds xStar))
  (hFullColumnRank :
    Function.Injective <| Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))
  (hSecondOrderSufficient :
    problem.toStandardPenaltyProblem.SecondOrderSufficientCondition xStar lambdaStar)

include problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
  hIterateTendsto hFullColumnRank hSecondOrderSufficient

/-- Helper for Chapter12 Theorem 12.1.6: the source scalar primal-dual error sum
`‖x_k - xStar‖ + ‖λ_k - lambdaStar‖` tends to `0`. -/
lemma primalDualErrorSum_tendsto_zero :
    Tendsto
      (fun k ↦ ‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)
      atTop (nhds 0) := by
  -- The primal error vanishes because the primal iterates converge to `xStar`.
  have hIterateErrorTendsto :
      Tendsto (fun k ↦ ‖method.sourceIterate k - xStar‖) atTop (nhds 0) := by
    have hIterateSubTendsto :
        Tendsto (fun k ↦ method.sourceIterate k - xStar) atTop (nhds (0 : Point)) := by
      simpa using hIterateTendsto.sub_const xStar
    simpa using hIterateSubTendsto.norm
  -- The multiplier error vanishes because Theorem 12.1.4 already gives multiplier convergence.
  have hMultiplierErrorTendsto :
      Tendsto (fun k ↦ ‖method.sourceMultiplier k - lambdaStar‖) atTop (nhds 0) := by
    have hMultiplierTendsto :
        Tendsto method.sourceMultiplier atTop (nhds lambdaStar) :=
      lagrangeNewtonMethod_multiplier_tendsto
        problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hIterateTendsto hFullColumnRank hSecondOrderSufficient
    have hMultiplierSubTendsto :
        Tendsto (fun k ↦ method.sourceMultiplier k - lambdaStar) atTop (nhds (0 : Multiplier)) := by
      simpa using hMultiplierTendsto.sub_const lambdaStar
    simpa using hMultiplierSubTendsto.norm
  -- Adding the two vanishing scalar errors recovers the source quantity `ε_k`.
  simpa using hIterateErrorTendsto.add hMultiplierErrorTendsto

/-- Helper for Chapter12 Theorem 12.1.6: recursively iterate Lemma 12.1.5 to bound the shifted
scalar primal-dual error sum by the product of consecutive primal errors times the initial
scalar error sum. -/
lemma primalDualErrorSum_shifted_isBigO_iterateErrorProd_mul_primalDualErrorSum
    (p : ℕ) :
    (fun k ↦
      ‖method.sourceIterate (k + (p + 1)) - xStar‖ +
        ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖) =O[atTop]
      (fun k ↦
        (Finset.prod (Finset.range (p + 1))
          (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) *
          (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)) := by
  induction p with
  | zero =>
      -- The base case is exactly the one-step scalar recurrence from Lemma 12.1.5.
      simpa using
        LagrangeNewtonMethod.sourceErrorSum_succ_isBigO
          method xStar lambdaStar problem hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hIterateTendsto hFullColumnRank hSecondOrderSufficient
  | succ p ih =>
      -- Shift the one-step recurrence to the stage `k + (p + 1)`.
      have hShift :
          (fun k ↦
            ‖method.sourceIterate ((k + (p + 1)) + 1) - xStar‖ +
              ‖method.sourceMultiplier ((k + (p + 1)) + 1) - lambdaStar‖) =O[atTop]
            (fun k ↦
              ‖method.sourceIterate (k + (p + 1)) - xStar‖ *
                (‖method.sourceIterate (k + (p + 1)) - xStar‖ +
                  ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖)) :=
        (LagrangeNewtonMethod.sourceErrorSum_succ_isBigO
          method xStar lambdaStar problem hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
          hIterateTendsto hFullColumnRank hSecondOrderSufficient).comp_tendsto
            (Filter.tendsto_add_atTop_nat (p + 1))
      -- Multiply the shifted one-step recurrence by the inductive product bound.
      have hMul :
          (fun k ↦
            ‖method.sourceIterate (k + (p + 1)) - xStar‖ *
              (‖method.sourceIterate (k + (p + 1)) - xStar‖ +
                ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖)) =O[atTop]
            (fun k ↦
              ‖method.sourceIterate (k + (p + 1)) - xStar‖ *
                ((Finset.prod (Finset.range (p + 1))
                  (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) *
                  (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖))) :=
        (Asymptotics.isBigO_refl
          (fun k ↦ ‖method.sourceIterate (k + (p + 1)) - xStar‖) atTop).mul ih
      -- Reorder the scalar factors to match the product over `Finset.range (p + 2)`.
      simpa [Finset.prod_range_succ, Nat.add_assoc, mul_assoc, mul_left_comm, mul_comm] using
        hShift.trans hMul

/-- Helper for Chapter12 Theorem 12.1.6: the primal iterate error is bounded by the same shifted
product-times-scalar-error quantity as the larger primal-dual error sum. -/
lemma iterateError_shifted_isBigO_iterateErrorProd_mul_primalDualErrorSum
    (p : ℕ) :
    (fun k ↦ ‖method.sourceIterate (k + (p + 1)) - xStar‖) =O[atTop]
      (fun k ↦
        (Finset.prod (Finset.range (p + 1))
          (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) *
          (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)) := by
  -- Compare the primal error with the larger scalar primal-dual error sum pointwise.
  have hIterateLeSum :
      (fun k ↦ ‖method.sourceIterate (k + (p + 1)) - xStar‖) =O[atTop]
        (fun k ↦
          ‖method.sourceIterate (k + (p + 1)) - xStar‖ +
            ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖) := by
    refine Asymptotics.IsBigO.of_bound 1 <| Filter.Eventually.of_forall ?_
    intro k
    have hle :
        ‖method.sourceIterate (k + (p + 1)) - xStar‖ ≤
          ‖method.sourceIterate (k + (p + 1)) - xStar‖ +
            ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖ :=
      le_add_of_nonneg_right (norm_nonneg _)
    have hsum_nonneg :
        0 ≤
          ‖method.sourceIterate (k + (p + 1)) - xStar‖ +
            ‖method.sourceMultiplier (k + (p + 1)) - lambdaStar‖ :=
      add_nonneg (norm_nonneg _) (norm_nonneg _)
    simpa
      [Real.norm_eq_abs, one_mul, abs_of_nonneg (norm_nonneg _), abs_of_nonneg hsum_nonneg]
      using hle
  -- Then insert the recursive bound for the larger source error quantity.
  exact hIterateLeSum.trans <|
    primalDualErrorSum_shifted_isBigO_iterateErrorProd_mul_primalDualErrorSum
      problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hIterateTendsto hFullColumnRank hSecondOrderSufficient p

/-- Superlinear-convergence part of Chapter12 Theorem 12.1.6: under the assumptions of
Theorem 12.1.4, the primal iterate sequence `x_k` converges to `xStar` superlinearly in the
canonical Chapter 03 sense. -/
theorem lagrangeNewtonMethod_iterate_converges_superlinearly
    : HasSuperlinearConvergenceTo method.sourceIterate xStar := by
  -- The vanishing scalar source error becomes the extra little-`o` factor in the one-step bound.
  have hPrimalDualErrorSumLittleOOne :
      (fun k ↦ ‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖) =o[atTop]
        fun _ ↦ (1 : ℝ) := by
    rw [Asymptotics.isLittleO_one_iff ℝ]
    simpa using
      primalDualErrorSum_tendsto_zero
        problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hOneStepLittleO :
      (fun k ↦
        ‖method.sourceIterate k - xStar‖ *
          (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)) =o[atTop]
        (fun k ↦ ‖method.sourceIterate k - xStar‖) := by
    -- Spend the factor `‖x_k - xStar‖ + ‖λ_k - lambdaStar‖ = o(1)` at the end.
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      hPrimalDualErrorSumLittleOOne.mul_isBigO
        (Asymptotics.isBigO_refl (fun k ↦ ‖method.sourceIterate k - xStar‖) atTop)
  have hIterateLittleO :
      (fun k ↦ ‖method.sourceIterate (k + 1) - xStar‖) =o[atTop]
        (fun k ↦ ‖method.sourceIterate k - xStar‖) := by
    -- Route correction: keep the scalar primal-dual error sum from Lemma 12.1.5 until this last
    -- asymptotic composition step; an iterate-only recurrence is too weak for the source proof.
    exact
      (iterateError_shifted_isBigO_iterateErrorProd_mul_primalDualErrorSum
        problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hIterateTendsto hFullColumnRank hSecondOrderSufficient 0).trans_isLittleO
        (by simpa using hOneStepLittleO)
  exact
    { tendsto := hIterateTendsto
      isLittleO := hIterateLittleO }

/-- Bridge form of Theorem 12.1.6 (1): the canonical superlinear-convergence owner on
`method.sourceIterate` recovers the source little-`o` error formula
`‖x_(k + 1) - xStar‖ = o(‖x_k - xStar‖)` along `atTop`. -/
theorem lagrangeNewtonMethod_iterate_error_succ_isLittleO_iterateError
    :
    (fun k ↦ ‖method.sourceIterate (k + 1) - xStar‖) =o[atTop]
      fun k ↦ ‖method.sourceIterate k - xStar‖ :=
  (lagrangeNewtonMethod_iterate_converges_superlinearly
    problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
    hIterateTendsto hFullColumnRank hSecondOrderSufficient).isLittleO

/-- Chapter12 Theorem 12.1.6: under the assumptions of Theorem 12.1.4, for every natural
number `p`, formula `(12.1.41)` holds in the denominator-safe shifted form
`‖x_(k + p + 1) - xStar‖ = o(∏ j in Finset.range (p + 1), ‖x_(k + j) - xStar‖)` along
`atTop`; this is the same product of `p + 1` consecutive iterate errors as
`‖x_(k + 1) - xStar‖ = o(‖x_k - xStar‖ * ∏_{j = 1}^p ‖x_(k - j) - xStar‖)` after shifting the
index by `p`. The endpoint `p = 0` is exactly the part `(1)` little-`o` formula, and together
with the preceding theorem it records the full source statement. -/
theorem lagrangeNewtonMethod_iterate_error_shifted_isLittleO_prod
    (p : ℕ) :
    (fun k ↦ ‖method.sourceIterate (k + (p + 1)) - xStar‖) =o[atTop]
      (fun k ↦ Finset.prod (Finset.range (p + 1))
        (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) := by
  have hPrimalDualErrorSumLittleOOne :
      (fun k ↦ ‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖) =o[atTop]
        fun _ ↦ (1 : ℝ) := by
    -- The same vanishing source error drives the final product estimate.
    rw [Asymptotics.isLittleO_one_iff ℝ]
    simpa using
      primalDualErrorSum_tendsto_zero
        problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
        hIterateTendsto hFullColumnRank hSecondOrderSufficient
  have hProductLittleO :
      (fun k ↦
        (Finset.prod (Finset.range (p + 1))
          (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) *
          (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)) =o[atTop]
        (fun k ↦
          Finset.prod (Finset.range (p + 1))
            (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖)) := by
    -- Once the recursive `=O` bound is in place, only the vanishing source factor remains.
    simpa [mul_comm, mul_left_comm, mul_assoc] using
      hPrimalDualErrorSumLittleOOne.mul_isBigO
        (Asymptotics.isBigO_refl
          (fun k ↦
            Finset.prod (Finset.range (p + 1))
              (fun j ↦ ‖method.sourceIterate (k + j) - xStar‖))
          atTop)
  -- Route correction: recurse on the source scalar primal-dual error sum, then spend that
  -- factor at the very end to recover the iterate-only source formula `(12.1.41)`.
  exact
    (iterateError_shifted_isBigO_iterateErrorProd_mul_primalDualErrorSum
      problem method xStar lambdaStar hRegular hMethod hObjectiveContDiffOn hConstraintContDiffOn
      hIterateTendsto hFullColumnRank hSecondOrderSufficient p).trans_isLittleO
      hProductLittleO

omit hRegular

/-- The missing condition for the multiplier conclusion of (12.1.34)
can be stated entirely in terms of the accepted step lengths. With the
other printed hypotheses fixed, the condition is also necessary. -/
theorem lagrangeNewtonMethod_multiplier_iff_persistent :
    Tendsto method.sourceMultiplier atTop (nhds lambdaStar) ↔ method.PersistentSteps := by
  constructor
  · exact LagrangeNewtonMethod.persistent_of_multiplier_limit method xStar lambdaStar
      problem hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
      hFullColumnRank hSecondOrderSufficient
  · intro hs
    have hr := (LagrangeNewtonMethod.regular_iff_persistent method xStar lambdaStar
      problem hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
      hFullColumnRank hSecondOrderSufficient).mpr hs
    exact lagrangeNewtonMethod_multiplier_tendsto problem method xStar lambdaStar hr
      hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto hFullColumnRank
      hSecondOrderSufficient

/-- An alternative to the inverse-subsequence interface, valid after finite
termination or if the sum of accepted step sizes diverges. This collects
(12.1.34), (12.1.38), superlinear convergence and (12.1.41). -/
theorem lagrangeNewtonMethod_rates_of_persistent (hs : method.PersistentSteps) :
    Tendsto method.sourceMultiplier atTop (nhds lambdaStar) ∧
    ((fun k => ‖WithLp.toLp 2
      (method.sourceIterate (k+1) - xStar, method.sourceMultiplier (k+1) - lambdaStar)‖)
       =O[atTop] (fun k => ‖WithLp.toLp 2
        (method.sourceIterate k - xStar, method.sourceMultiplier k - lambdaStar)‖^2)) ∧
    ((fun k => ‖method.sourceIterate (k+1) - xStar‖ + ‖method.sourceMultiplier (k+1) - lambdaStar‖)
      =O[atTop] fun k => ‖method.sourceIterate k - xStar‖ *
        (‖method.sourceIterate k - xStar‖ + ‖method.sourceMultiplier k - lambdaStar‖)) ∧
    HasSuperlinearConvergenceTo method.sourceIterate xStar ∧
    ∀ p : ℕ, (fun k => ‖method.sourceIterate (k+(p+1)) - xStar‖) =o[atTop]
      (fun k => ∏ j ∈ Finset.range (p+1), ‖method.sourceIterate (k+j) - xStar‖) := by
  have hr := (LagrangeNewtonMethod.regular_iff_persistent method xStar lambdaStar
    problem hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
    hFullColumnRank hSecondOrderSufficient).mpr hs
  have hq := lagrangeNewtonMethod_converges_quadratically problem method xStar lambdaStar hr
    hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto hFullColumnRank
    hSecondOrderSufficient
  exact ⟨hq.1, hq.2, LagrangeNewtonMethod.sourceErrorSum_succ_isBigO method xStar lambdaStar
      problem hr hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto
      hFullColumnRank hSecondOrderSufficient,
    lagrangeNewtonMethod_iterate_converges_superlinearly problem method xStar lambdaStar hr
      hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto hFullColumnRank
      hSecondOrderSufficient,
    lagrangeNewtonMethod_iterate_error_shifted_isLittleO_prod problem method xStar lambdaStar hr
      hMethod hObjectiveContDiffOn hConstraintContDiffOn hIterateTendsto hFullColumnRank
      hSecondOrderSufficient⟩

end Theorem1216

#print axioms lagrangeNewtonStepSize
#print axioms lagrangeNewtonTrialPoint
#print axioms lagrangeNewtonTrialMultiplier

end
