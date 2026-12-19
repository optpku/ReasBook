/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import SunYuanOptimizationTheoryMethods.Chapter12.Assumption_12_6_1
import SunYuanOptimizationTheoryMethods.Chapter12.Definition_12_3_extra_1
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_6_2
import SunYuanOptimizationTheoryMethods.Chapter12.Lemma_12_7_2.Bridge
import SunYuanOptimizationTheoryMethods.Chapter12.SmoothExactPenaltyMethodSourceRun
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_2_3.Regularity
import SunYuanOptimizationTheoryMethods.Chapter12.Theorem_12_7_3
noncomputable section

open Filter

section

variable {n m : ℕ}
private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

-- Domain sampling for this file:
-- * primary domain: subsequential trial-step asymptotics for the source-facing Section 12.7
--   smooth exact penalty SQP sequences;
-- * sampled owner declarations:
--   `HasSuperlinearlyConvergentStep`,
--   `SmoothExactPenaltyMethod.sourceIterate`,
--   `SmoothExactPenaltyMethod.sourceSearchDirection`,
--   `SmoothExactPenaltyMethodRunFor`,
--   and `penaltyAndDirectionDecay_of_bounded`;
-- * source/core/bridge triage:
--   `eventually_fullStep_along_subsequence_of_trialPoint_isLittleO` is the source-facing theorem
--   because the book hypothesis is the literal little-`o` condition `(12.7.12)` and the
--   conclusion is the eventual genuine Step-4 update `(12.7.13)` on the source run;
--   `HasSuperlinearlyConvergentStep` is only a bridge owner once the natural denominator-zero
--   compatibility is supplied.
-- * primitive vs. derived API:
--   the primitive data are the fixed problem/run owner
--   `method : SmoothExactPenaltyMethodRunFor problem` and the Lemma 12.7.2 hypothesis package;
--   the explicit little-`o` condition is the source-facing asymptotic hypothesis, while the
--   totalized-ratio owner is derived bridge data.

variable
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstar : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκ : StrictMono κ)

include
  problem
  method
  hObjectiveC1
  hConstraintC1
  hx_bounded
  hd_bounded
  hB_bounded
  hA_fullColumnRank
  hδ
  hNullspaceCurvature
  hxstar
  κ
  hκ

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: a strictly monotone subsequence of natural numbers stays
on or above the diagonal. -/
private lemma selfLeOfStrictMonoNat
    {κ : ℕ → ℕ} (hκ : StrictMono κ) :
    ∀ i : ℕ, i ≤ κ i := by
  intro i
  induction i with
  | zero =>
      exact Nat.zero_le _
  | succ i ih =>
      -- Each strict step advances past the previous diagonal lower bound.
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih (hκ (Nat.lt_succ_self i)))

omit method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded hA_fullColumnRank hδ
  hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once `j0` is the first positive terminated stage, the
source-facing iterate sequence is frozen to `method.iterate j0` on every later stage. -/
private lemma sourceIterate_eq_iterate_of_firstTermination_tail
    (method : SmoothExactPenaltyMethodRunFor problem)
    {j0 k : ℕ}
    (hj0_ge1 : 1 ≤ j0)
    (hj0_term : method.terminatedAt j0)
    (hNoEarlier : ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j)
    (hjk : j0 < k) :
    method.sourceIterate k = method.iterate j0 := by
  classical
  -- The frozen source branch is triggered by the first terminated stage `j0`.
  have hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j :=
    ⟨j0, hj0_ge1, hjk, hj0_term⟩
  have hFindEq : Nat.find hPast = j0 := by
    apply Nat.le_antisymm
    · exact Nat.find_min' hPast ⟨hj0_ge1, hjk, hj0_term⟩
    · by_contra hNotLe
      have hFindSpec := Nat.find_spec hPast
      exact hNoEarlier (Nat.find hPast) hFindSpec.1 (lt_of_not_ge hNotLe) hFindSpec.2.2
  simp [SmoothExactPenaltyMethod.sourceIterate, hPast, hFindEq]

omit method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded hA_fullColumnRank hδ
  hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: after the first positive terminated stage, the
source-facing search directions are frozen to `0`. -/
private lemma sourceSearchDirection_eq_zero_of_firstTermination_tail
    (method : SmoothExactPenaltyMethodRunFor problem)
    {j0 k : ℕ}
    (hj0_ge1 : 1 ≤ j0)
    (hj0_term : method.terminatedAt j0)
    (hNoEarlier : ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j)
    (hjk : j0 < k) :
    method.sourceSearchDirection k = 0 := by
  classical
  -- The first terminated stage activates the frozen zero-direction tail.
  have hPast : ∃ j : ℕ, 1 ≤ j ∧ j < k ∧ method.terminatedAt j :=
    ⟨j0, hj0_ge1, hjk, hj0_term⟩
  have hFindEq : Nat.find hPast = j0 := by
    apply Nat.le_antisymm
    · exact Nat.find_min' hPast ⟨hj0_ge1, hjk, hj0_term⟩
    · by_contra hNotLe
      have hFindSpec := Nat.find_spec hPast
      exact hNoEarlier (Nat.find hPast) hFindSpec.1 (lt_of_not_ge hNotLe) hFindSpec.2.2
  let _ := hFindEq
  simp [SmoothExactPenaltyMethod.sourceSearchDirection, hPast]

omit method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the no-termination branch, every live Stage-3 start
penalty `σ_(k,0)` is the initial penalty `method.initialSigma`. -/
private lemma sigmaZero_eq_initialSigma_of_noTermination
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {k : ℕ} (hk : 1 ≤ k) :
    method.sigma k 0 = method.initialSigma := by
  have hSigmaStart_eq_initial :
      ∀ l : ℕ, 1 ≤ l → method.sigmaStart l = method.initialSigma := by
    intro l hl
    rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hl) with ⟨t, rfl⟩
    induction t with
    | zero =>
        -- Stage `1` starts from the recorded initial penalty parameter.
        simpa using method.sigmaStart_one
    | succ t ih =>
        have hk1 : 1 ≤ t + 1 := Nat.succ_le_succ (Nat.zero_le t)
        have hNotTerminated : ¬ method.terminatedAt (t + 1) :=
          hNoTermination (t + 1) hk1
        -- Each live stage carries its accepted inner-loop penalty to the next start value.
        calc
          method.sigmaStart (Nat.succ (Nat.succ t))
              = method.sigma (t + 1) (method.acceptedInnerIndex (t + 1)) :=
                method.sigmaStart_succ_eq_sigma hk1 hNotTerminated
          _ = method.sigmaStart (t + 1) :=
                method.sigma_eq_sigmaStart_of_live
                  (t + 1)
                  hk1
                  hNotTerminated
                  (method.acceptedInnerIndex (t + 1))
                  le_rfl
          _ = method.initialSigma := ih hk1
  have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk
  -- Normalize `σ_(k,0)` to the carried stage-start value and then to `initialSigma`.
  calc
    method.sigma k 0 = method.sigmaStart k :=
      method.sigma_zero_eq_sigmaStart k hk hNotTerminated
    _ = method.initialSigma := hSigmaStart_eq_initial k hk

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the active no-termination branch, the Step-3
admissibility condition at the initial inner-loop index `0` rewrites to the fixed start penalty
`method.initialSigma`. -/
private lemma zeroIndexSlopeConditionAtInitialSigma_of_noTermination
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {k : ℕ} (hk : 1 ≤ k) :
    method.phiDerivAtZero k 0 ≤
        -((1 / 2 : ℝ) *
            (inner ℝ
                (method.searchDirection k)
                (method.hessianOperator k (method.searchDirection k)) +
              method.initialSigma *
                ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ∧
      -((1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection k)
              (method.hessianOperator k (method.searchDirection k)) +
            method.initialSigma *
              ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤
        -((1 / 4 : ℝ) *
            method.initialSigma *
            ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ)) := by
  have hNotTerminated : ¬ method.terminatedAt k := hNoTermination k hk
  rcases method.isFor with ⟨_, _, _, _, _, hSigmaBridge, _⟩
  by_cases hAcceptedZero : method.acceptedInnerIndex k = 0
  · have hAcceptedSigma :
        method.sigmaCondition k 0 (method.sigma k 0) := by
      -- If the accepted inner-loop index is already `0`, Step 3 records admissibility there.
      simpa [hAcceptedZero] using method.acceptedSigmaCondition_at hk hNotTerminated
    have hSlope :
        satisfiesSmoothExactPenaltySlopeCondition problem method.toSmoothExactPenaltyMethod k 0
          (method.sigma k 0) :=
      (hSigmaBridge k 0 (method.sigma k 0)).1 hAcceptedSigma
    -- Replace the live penalty value `σ_(k,0)` by the fixed start penalty `initialSigma`.
    rw [satisfiesSmoothExactPenaltySlopeCondition_iff] at hSlope
    have hSigma0 : method.sigma k 0 = method.initialSigma :=
      sigmaZero_eq_initialSigma_of_noTermination
        (problem := problem)
        (method := method)
        hNoTermination
        hk
    simpa [hSigma0] using hSlope
  · have hAcceptedPos : 0 < method.acceptedInnerIndex k :=
      Nat.pos_iff_ne_zero.mpr hAcceptedZero
    have hRejectedSigma :
        method.sigmaCondition k 0 (method.sigma k 0) :=
      (method.rejectedBeforeAccepted_at hk hNotTerminated hAcceptedPos).1
    have hSlope :
        satisfiesSmoothExactPenaltySlopeCondition problem method.toSmoothExactPenaltyMethod k 0
          (method.sigma k 0) :=
      (hSigmaBridge k 0 (method.sigma k 0)).1 hRejectedSigma
    -- When the accepted index is positive, the rejected index `0` is still sigma-admissible.
    rw [satisfiesSmoothExactPenaltySlopeCondition_iff] at hSlope
    have hSigma0 : method.sigma k 0 = method.initialSigma :=
      sigmaZero_eq_initialSigma_of_noTermination
        (problem := problem)
        (method := method)
        hNoTermination
        hk
    simpa [hSigma0] using hSlope

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the active no-termination branch, the initial
Step-3 trial derivative is always nonpositive. -/
private lemma phiDerivAtZero_nonpos_of_noTermination
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    {k : ℕ} (hk : 1 ≤ k) :
    method.phiDerivAtZero k 0 ≤ 0 := by
  rcases
      zeroIndexSlopeConditionAtInitialSigma_of_noTermination
        problem method hNoTermination hk with
    ⟨hSlopeMain, hSlopeAux⟩
  have hNormSqNonneg :
      0 ≤ ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ) :=
    sq_nonneg _
  have hQuarterNonneg :
      0 ≤
        (1 / 4 : ℝ) * method.initialSigma *
          ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ) := by
    have hQuarterFactorNonneg : 0 ≤ (1 / 4 : ℝ) * method.initialSigma := by
      exact mul_nonneg (by norm_num) method.initialSigma_pos.le
    exact mul_nonneg hQuarterFactorNonneg hNormSqNonneg
  have hModelNonpos :
      -((1 / 2 : ℝ) *
          (inner ℝ
              (method.searchDirection k)
              (method.hessianOperator k (method.searchDirection k)) +
            method.initialSigma *
              ‖problem.constraintVector (method.iterate k)‖ ^ (2 : ℕ))) ≤ 0 :=
    le_trans hSlopeAux (by nlinarith [hQuarterNonneg])
  -- The initial derivative is bounded above by the same nonpositive model quantity.
  exact le_trans hSlopeMain hModelNonpos

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: if the full initial trial at inner index `0` already
satisfies the sufficient-decrease test, then the accepted Powell-Yuan step is the full step
`1`. -/
private lemma stepSizeAt_eq_one_of_fullStepDecreaseAtZero
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hDecrease :
      powellYuanSufficientDecrease
        (method.phi k 0)
        (method.phiDerivAtZero k 0)
        method.μ
        1) :
    method.stepSizeAt k = 1 := by
  have hAcceptedZero : method.acceptedInnerIndex k = 0 := by
    by_contra hAcceptedNeZero
    have hAcceptedPos : 0 < method.acceptedInnerIndex k :=
      Nat.pos_iff_ne_zero.mpr hAcceptedNeZero
    have hRejectedZero :
        ¬ powellYuanSufficientDecrease
          (method.phi k 0)
          (method.phiDerivAtZero k 0)
          method.μ
          (method.beta k 0) :=
      (method.rejectedBeforeAccepted_at hk hNotTerminated hAcceptedPos).2
    -- A positive accepted index would force the initial full trial `βₖ,0 = 1` to be rejected.
    exact hRejectedZero (by simpa [method.beta_zero_at hk hNotTerminated] using hDecrease)
  -- Once the accepted index is `0`, the accepted steplength is definitionally the initial trial.
  rw [PowellYuanMethod.stepSizeAt_eq, hAcceptedZero, method.beta_zero_at hk hNotTerminated]

omit method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the source little-`o` trial-point estimate along a
strict subsequence upgrades to convergence of the source trial points to `xStar` and convergence
of the source search directions to `0` along the same subsequence. -/
private lemma sourceTrialAndDirectionAlong_of_sourceTrialLittleO
    (method : SmoothExactPenaltyMethodRunFor problem)
    {xStar : Point n}
    (hxstar : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκ : StrictMono κ)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    Tendsto
        (fun i : ℕ ↦ method.sourceIterate (κ i) + method.sourceSearchDirection (κ i))
        atTop
        (nhds xStar) ∧
      Tendsto (fun i : ℕ ↦ method.sourceSearchDirection (κ i)) atTop (nhds (0 : Point n)) := by
  have hκTendsto : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hSourceIterateAlong :
      Tendsto (fun i : ℕ ↦ method.sourceIterate (κ i)) atTop (nhds xStar) :=
    hxstar.comp hκTendsto
  have hSourceIterateErrorZero :
      Tendsto (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖) atTop (nhds (0 : ℝ)) := by
    exact (tendsto_iff_norm_sub_tendsto_zero).1 hSourceIterateAlong
  have hSourceTrialErrorZero :
      Tendsto
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖)
        atTop
        (nhds (0 : ℝ)) :=
    htrial.tendsto_zero_of_tendsto hSourceIterateErrorZero
  have hSourceTrialAlong :
      Tendsto
        (fun i : ℕ ↦ method.sourceIterate (κ i) + method.sourceSearchDirection (κ i))
        atTop
        (nhds xStar) := by
    -- The source trial-point error tends to zero relative to the iterate error, hence absolutely.
    exact (tendsto_iff_norm_sub_tendsto_zero).2 <| by
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hSourceTrialErrorZero
  have hSourceDirectionAlong :
      Tendsto (fun i : ℕ ↦ method.sourceSearchDirection (κ i)) atTop (nhds (0 : Point n)) := by
    have hDifference :
        Tendsto
          (fun i : ℕ ↦
            (method.sourceIterate (κ i) + method.sourceSearchDirection (κ i)) -
              method.sourceIterate (κ i))
          atTop
          (nhds (xStar - xStar)) :=
      hSourceTrialAlong.sub hSourceIterateAlong
    -- Subtract the source iterate tail from the trial-point tail to recover the direction tail.
    simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hDifference
  exact ⟨hSourceTrialAlong, hSourceDirectionAlong⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the active no-termination branch, the source-facing
subsequence data can be rewritten to the actual owners, and the trial points along `κ` still
converge to `xStar` while `σ_(κ i,0)` stays at the fixed initial penalty. -/
private lemma actualTailData_of_sourceTrialLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (_hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (_hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (_hx_bounded : Bornology.IsBounded (Set.range method.sourceIterate))
    (_hd_bounded : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (_hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (_hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (_hδ : 0 < δ)
    (_hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstar : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκ : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    Tendsto (fun i : ℕ ↦ method.iterate (κ i)) atTop (nhds xStar) ∧
      Tendsto (fun i : ℕ ↦ method.searchDirection (κ i)) atTop (nhds (0 : Point n)) ∧
      Tendsto (fun i : ℕ ↦ method.iterate (κ i) + method.searchDirection (κ i)) atTop (nhds xStar) ∧
      ∀ᶠ i : ℕ in atTop, method.sigma (κ i) 0 = method.initialSigma := by
  have hκTendsto : Tendsto κ atTop atTop := hκ.tendsto_atTop
  have hκEventuallyPos : ∀ᶠ i : ℕ in atTop, 1 ≤ κ i := by
    -- A strictly monotone subsequence eventually stays in the positive-stage regime.
    filter_upwards [eventually_ge_atTop 1] with i hi
    exact le_trans hi (selfLeOfStrictMonoNat hκ i)
  have hSourceIterateEqAlong :
      (fun i : ℕ ↦ method.iterate (κ i)) =ᶠ[atTop]
        (fun i : ℕ ↦ method.sourceIterate (κ i)) := by
    -- On the active branch, the source-facing iterate owner agrees with the actual iterate.
    refine Filter.Eventually.of_forall ?_
    intro i
    have hNoUpTo :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ i ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    symm
    exact
      SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
        method.toSmoothExactPenaltyMethod
        hNoUpTo
  have hActualIterateAlong :
      Tendsto (fun i : ℕ ↦ method.iterate (κ i)) atTop (nhds xStar) := by
    have hSourceIterateAlong :
        Tendsto (fun i : ℕ ↦ method.sourceIterate (κ i)) atTop (nhds xStar) :=
      hxstar.comp hκTendsto
    exact Tendsto.congr' hSourceIterateEqAlong.symm hSourceIterateAlong
  rcases
      sourceTrialAndDirectionAlong_of_sourceTrialLittleO
        (problem := problem)
        (method := method)
        hxstar
        κ
        hκ
        htrial with
    ⟨hSourceTrialAlong, hSourceDirectionAlong⟩
  have hSourceDirectionNormAlong :
      Tendsto (fun i : ℕ ↦ ‖method.sourceSearchDirection (κ i)‖) atTop (nhds (0 : ℝ)) :=
    (tendsto_zero_iff_norm_tendsto_zero).1 hSourceDirectionAlong
  have hActualDirectionNormAlong :
      Tendsto (fun i : ℕ ↦ ‖method.searchDirection (κ i)‖) atTop (nhds (0 : ℝ)) := by
    have hSourceDirectionEqAlong :
        (fun i : ℕ ↦ ‖method.searchDirection (κ i)‖) =ᶠ[atTop]
          (fun i : ℕ ↦ ‖method.sourceSearchDirection (κ i)‖) := by
      filter_upwards [hκEventuallyPos] with i hκi
      have hNoUpTo :
          ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ i ∧ method.terminatedAt j := by
        intro hHit
        rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
        exact hNoTermination j hj1 hjTerm
      have hEq :
          method.sourceSearchDirection (κ i) = method.searchDirection (κ i) :=
        SmoothExactPenaltyMethod.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
          method.toSmoothExactPenaltyMethod
          hNoUpTo
      simp [hEq]
    exact Tendsto.congr' hSourceDirectionEqAlong.symm hSourceDirectionNormAlong
  have hActualDirectionAlong :
      Tendsto (fun i : ℕ ↦ method.searchDirection (κ i)) atTop (nhds (0 : Point n)) :=
    tendsto_zero_iff_norm_tendsto_zero.2 hActualDirectionNormAlong
  have hActualTrialAlong :
      Tendsto
        (fun i : ℕ ↦ method.iterate (κ i) + method.searchDirection (κ i))
        atTop
        (nhds xStar) := by
    have hSourceTrialEqAlong :
        (fun i : ℕ ↦ method.iterate (κ i) + method.searchDirection (κ i)) =ᶠ[atTop]
          (fun i : ℕ ↦ method.sourceIterate (κ i) + method.sourceSearchDirection (κ i)) := by
      filter_upwards [hκEventuallyPos] with i hκi
      have hNoUpTo :
          ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ i ∧ method.terminatedAt j := by
        intro hHit
        rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
        exact hNoTermination j hj1 hjTerm
      have hIterEq :
          method.sourceIterate (κ i) = method.iterate (κ i) :=
        SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
          method.toSmoothExactPenaltyMethod
          hNoUpTo
      have hDirEq :
          method.sourceSearchDirection (κ i) = method.searchDirection (κ i) :=
        SmoothExactPenaltyMethod.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
          method.toSmoothExactPenaltyMethod
          hNoUpTo
      simp [hIterEq, hDirEq]
    exact Tendsto.congr' hSourceTrialEqAlong.symm hSourceTrialAlong
  have hSigmaTail :
      ∀ᶠ i : ℕ in atTop, method.sigma (κ i) 0 = method.initialSigma := by
    -- Every positive live stage starts Step 3 from the fixed initial penalty parameter.
    filter_upwards [hκEventuallyPos] with i hκi
    exact sigmaZero_eq_initialSigma_of_noTermination
      (problem := problem)
      (method := method)
      hNoTermination
      hκi
  exact ⟨hActualIterateAlong, hActualDirectionAlong, hActualTrialAlong, hSigmaTail⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: any convergent sequence in a seminormed group is
eventually contained in one fixed closed norm ball. -/
private lemma eventualNormBoundOfTendsto
    {α : Type*} [SeminormedAddCommGroup α]
    (u : ℕ → α) {uBar : α}
    (hu : Tendsto u atTop (nhds uBar)) :
    ∃ C > 0, ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ‖u t‖ ≤ C := by
  let C : ℝ := ‖uBar‖ + 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  have hTail : ∀ᶠ t in atTop, u t ∈ Metric.ball uBar 1 :=
    hu.eventually (Metric.ball_mem_nhds uBar zero_lt_one)
  rw [Filter.eventually_atTop] at hTail
  rcases hTail with ⟨K, hK⟩
  refine ⟨C, hC_pos, K, ?_⟩
  intro t ht
  have hDist : dist (u t) uBar < 1 := by
    simpa [Metric.mem_ball] using hK t ht
  have hNormSub : ‖u t - uBar‖ < 1 := by
    simpa [dist_eq_norm] using hDist
  have hNormLe : ‖u t‖ ≤ ‖u t - uBar‖ + ‖uBar‖ := by
    -- Rewrite `u t` as the tail displacement from its limit and apply the triangle inequality.
    simpa [sub_add_cancel] using (norm_add_le (u t - uBar) uBar)
  have hNormLt : ‖u t‖ < C := by
    dsimp [C]
    linarith
  exact hNormLt.le

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the active branch, the source nullspace-curvature
assumption transfers from the source-facing owners to the actual stage data. -/
private lemma nullspaceCurvatureActual_of_noTermination
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {δ : ℝ}
    (hNullspaceCurvature :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
      (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
        δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d) := by
  rcases method.isFor with
    ⟨_pseudoinverseField, _hPseudoInv, _hSubproblemObjective, _hConstraintValue, _hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  have hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    funext lam
    exact hConstraintJacobianRaw x lam
  intro k hk d hd
  have hNoUpTo :
      ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
    intro hHit
    rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
    exact hNoTermination j hj1 hjTerm
  let A := Matrix.toEuclideanLin (problem.constraintGradientMatrix (method.iterate k))
  have hAdjointContinuous :
      A.adjoint.toContinuousLinearMap = A.toContinuousLinearMap.adjoint :=
    LinearMap.adjoint_toContinuousLinearMap A
  have hJacobianEq :
      method.constraintJacobian (method.iterate k) = A.toContinuousLinearMap := by
    ext lam i
    calc
      (method.constraintJacobian (method.iterate k) lam) i =
          (problem.constraintGradientCombination (method.iterate k) lam) i := by
            exact congrArg (fun v : Point n ↦ v i) (congrFun (hConstraintJacobian (method.iterate k)) lam)
      _ = (A lam) i := by
            simp [A, EqualityConstrainedProblem.constraintGradientCombination_eq,
              EqualityConstrainedProblem.constraintGradientMatrix_apply,
              Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  have hdCont : A.toContinuousLinearMap.adjoint d = 0 := by
    -- Rewrite the method-owned Jacobian back to the canonical matrix action.
    simpa [hJacobianEq] using hd
  have hdLinear : A.adjoint d = 0 := by
    -- Move from the continuous-linear-map adjoint back to the linear adjoint used upstream.
    have hApply :
        A.adjoint d = A.toContinuousLinearMap.adjoint d :=
      congrArg (fun f : Point n →L[ℝ] LagrangeNewtonMultiplier m ↦ f d) hAdjointContinuous
    rw [hApply]
    exact hdCont
  have hSourceCurvature :
      δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d) :=
    hNullspaceCurvature k hk d (by
      -- On the no-termination branch, the source iterate owner is the actual iterate.
      simpa [A,
        SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
          method.toSmoothExactPenaltyMethod
          hNoUpTo] using hdLinear)
  -- The source Hessian owner also agrees with the actual Hessian operator on the same branch.
  simpa [SmoothExactPenaltyMethod.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt
    method.toSmoothExactPenaltyMethod hNoUpTo] using hSourceCurvature

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: for fixed stage data, the normalized smooth exact
penalty trial path is continuous on `[0, 1]` and differentiable on `(0, 1)`. -/
private lemma smoothExactPenaltyTrialPath_regularOnUnitInterval
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n) (β σ : ℝ) :
    let g : ℝ → ℝ := fun α : ℝ ↦
      smoothExactPenaltyTrialPath
        problem
        pseudoinverseField
        x
        d
        β
        σ
        α
    ContinuousOn g (Set.Icc (0 : ℝ) 1) ∧
      DifferentiableOn ℝ g (Set.Ioo (0 : ℝ) 1) := by
  let g : ℝ → ℝ := fun α : ℝ ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      x
      d
      β
      σ
      α
  have hDiff : Differentiable ℝ g := by
    -- Use `ContDiff` on the full profile and only then descend to differentiability.
    have hContDiff : ContDiff ℝ 1 g := by
      dsimp [g, smoothExactPenaltyTrialPath]
      simp [EqualityConstrainedProblem.constraintVector, dotProduct,
        EuclideanSpace.real_norm_sq_eq]
      fun_prop
    exact hContDiff.differentiable (by norm_num)
  exact ⟨hDiff.continuous.continuousOn, hDiff.differentiableOn⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: a lower singular-value bound for the equality-constraint
Jacobian controls Fletcher's multiplier estimate by the objective-gradient norm at the same
point. -/
private lemma fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
    (problem : EqualityConstrainedProblem n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {x : Point n} {γ : ℝ}
    (hLower :
      ∀ lam : LagrangeNewtonMultiplier m,
        γ * ‖lam‖ ≤ ‖Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam‖) :
    γ *
        ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            x‖ ≤
      ‖gradient problem.objective x‖ := by
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let g : Point n := gradient problem.objective x
  let lam : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let y : Point n := Matrix.toEuclideanLin (A x * pseudoinverseField x) g
  have hConstraintJacobianEq :
      constraintJacobian problem.constraintVector x = problem.constraintGradientMatrix x := by
    ext row col
    simp [constraintJacobian, EqualityConstrainedProblem.constraintGradientMatrix,
      EqualityConstrainedProblem.constraintVector]
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the canonical Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, hConstraintJacobianEq] using hPseudoInv x
  have hImageEq :
      Matrix.toEuclideanLin (A x) lam = y := by
    -- `A(x) λ(x)` is the orthogonal projection of the gradient onto `range A(x)`.
    dsimp [lam, y, g]
    rw [fletcherMultiplierEstimate1023_apply, toEuclideanLin_mul_apply]
  have hAdjointDiff :
      Matrix.toEuclideanLin ((A x).transpose) (g - y) = 0 := by
    -- The Penrose identities make the residual orthogonal to the Jacobian row space.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (g - y)
          = Matrix.toEuclideanLin ((A x).transpose) g -
              Matrix.toEuclideanLin ((A x).transpose) y := by
                simp [y]
      _ = Matrix.toEuclideanLin ((A x).transpose) g -
            Matrix.toEuclideanLin ((A x).transpose * (A x * pseudoinverseField x)) g := by
              rw [toEuclideanLin_mul_apply]
      _ = 0 := by
            have hMul :
                (A x).transpose * (A x * pseudoinverseField x) = (A x).transpose := by
              calc
                (A x).transpose * (A x * pseudoinverseField x)
                    = ((A x).transpose * A x) * pseudoinverseField x := by
                        rw [Matrix.mul_assoc]
                _ = (A x).transpose := by
                      rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
            rw [hMul]
            simp
  have hDiffOrth :
      g - y ∈ (Matrix.toEuclideanLin (A x)).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases hw with ⟨z, rfl⟩
    have hDot :
        dotProduct (Matrix.toEuclideanLin (A x) z) (g - y) =
          dotProduct z (Matrix.toEuclideanLin ((A x).transpose) (g - y)) :=
      dotProduct_toEuclideanLin_eq_transpose (A x) z (g - y)
    rw [hAdjointDiff] at hDot
    rw [dotProduct_eq_inner_right] at hDot
    simpa [real_inner_comm] using hDot
  have hyRange : y ∈ (Matrix.toEuclideanLin (A x)).range := by
    refine ⟨lam, ?_⟩
    simp [hImageEq]
  have hInnerZero : inner ℝ y (g - y) = 0 := by
    -- The projected component and the orthogonal residual form a Pythagorean split.
    have hInnerZero' : inner ℝ (g - y) y = 0 :=
      Submodule.inner_left_of_mem_orthogonal hyRange hDiffOrth
    simpa [real_inner_comm] using hInnerZero'
  have hNormLe : ‖y‖ ≤ ‖g‖ := by
    have hNormSq :
        ‖g‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by
      calc
        ‖g‖ ^ (2 : ℕ) = ‖y + (g - y)‖ ^ (2 : ℕ) := by simp
        _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y (g - y) + ‖g - y‖ ^ (2 : ℕ) := by
              simpa using norm_add_sq_real y (g - y)
        _ = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
    nlinarith [sq_nonneg ‖g - y‖, norm_nonneg y, norm_nonneg g, hNormSq]
  calc
    γ * ‖fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x‖
        = γ * ‖lam‖ := by rfl
    _ ≤ ‖Matrix.toEuclideanLin (A x) lam‖ := hLower lam
    _ = ‖y‖ := by rw [hImageEq]
    _ ≤ ‖g‖ := hNormLe
    _ = ‖gradient problem.objective x‖ := by rfl

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: any solution of the frozen normal equation
`Aᵀ A λ = Aᵀ g` is controlled by the same Jacobian lower bound as Fletcher's multiplier
estimate. -/
private lemma normalEquationSolution_norm_mul_le_of_jacobianLowerBound
    {A : Matrix (Fin n) (Fin m) ℝ}
    {g : Point n}
    {lam : LagrangeNewtonMultiplier m}
    {γ : ℝ}
    (hNormal :
      Matrix.toEuclideanLin (A.transpose * A) lam =
        Matrix.toEuclideanLin (A.transpose) g)
    (hLower :
      ∀ mu : LagrangeNewtonMultiplier m,
        γ * ‖mu‖ ≤ ‖Matrix.toEuclideanLin A mu‖) :
    γ * ‖lam‖ ≤ ‖g‖ := by
  let y : Point n := Matrix.toEuclideanLin A lam
  have hAdjointDiff :
      Matrix.toEuclideanLin (A.transpose) (g - y) = 0 := by
    -- Subtract the normal-equation image from the right-hand side to isolate the orthogonal
    -- residual.
    calc
      Matrix.toEuclideanLin (A.transpose) (g - y)
          = Matrix.toEuclideanLin (A.transpose) g -
              Matrix.toEuclideanLin (A.transpose) y := by
                simp [y]
      _ = Matrix.toEuclideanLin (A.transpose) g -
            Matrix.toEuclideanLin (A.transpose * A) lam := by
              rw [toEuclideanLin_mul_apply]
      _ = 0 := by rw [hNormal]; simp
  have hDiffOrth :
      g - y ∈ (Matrix.toEuclideanLin A).rangeᗮ := by
    rw [Submodule.mem_orthogonal]
    intro w hw
    rcases hw with ⟨z, rfl⟩
    have hDot :
        dotProduct (Matrix.toEuclideanLin A z) (g - y) =
          dotProduct z (Matrix.toEuclideanLin (A.transpose) (g - y)) :=
      dotProduct_toEuclideanLin_eq_transpose A z (g - y)
    rw [hAdjointDiff] at hDot
    rw [dotProduct_eq_inner_right] at hDot
    simpa [real_inner_comm] using hDot
  have hyRange : y ∈ (Matrix.toEuclideanLin A).range := by
    refine ⟨lam, ?_⟩
    simp [y]
  have hInnerZero : inner ℝ y (g - y) = 0 := by
    -- The image component and the orthogonal residual satisfy the Pythagorean cancellation.
    have hInnerZero' : inner ℝ (g - y) y = 0 :=
      Submodule.inner_left_of_mem_orthogonal hyRange hDiffOrth
    simpa [real_inner_comm] using hInnerZero'
  have hNormLe : ‖y‖ ≤ ‖g‖ := by
    have hNormSq :
        ‖g‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by
      calc
        ‖g‖ ^ (2 : ℕ) = ‖y + (g - y)‖ ^ (2 : ℕ) := by simp
        _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y (g - y) + ‖g - y‖ ^ (2 : ℕ) := by
              simpa using norm_add_sq_real y (g - y)
        _ = ‖y‖ ^ (2 : ℕ) + ‖g - y‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
    nlinarith [sq_nonneg ‖g - y‖, norm_nonneg y, norm_nonneg g, hNormSq]
  calc
    γ * ‖lam‖ ≤ ‖Matrix.toEuclideanLin A lam‖ := hLower lam
    _ = ‖y‖ := by rfl
    _ ≤ ‖g‖ := hNormLe

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the iterate tail inherits one uniform Jacobian-adjoint
lower bound from the full-column-rank limit Jacobian. -/
private lemma eventuallyConstraintJacobianLowerBound_of_iterateTail
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {xBar : Point n}
    (hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t → ∀ lam : LagrangeNewtonMultiplier m,
        γ * ‖lam‖ ≤ ‖method.constraintJacobian (method.iterate (κ t)) lam‖ := by
  rcases method.isFor with
    ⟨_pseudoinverseField, _hPseudoInv, _hSubproblemObjective, _hConstraintValue, _hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] LagrangeNewtonMultiplier m →L[ℝ] Point n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (LagrangeNewtonMultiplier m →ₗ[ℝ] Point n))).trans
      LinearMap.toContinuousLinearMap
  let AField : Point n → LagrangeNewtonMultiplier m →L[ℝ] Point n := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAFieldCont : ContinuousAt AField xBar := by
    -- The Jacobian matrix field is continuous under the global `C¹` hypotheses.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (whp_constraintGradientMatrix_continuous problem hConstraintC1).continuousAt
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt AField xBar := by
    intro y₁ y₂ hEq
    have hEq' :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xBar) y₁ =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xBar) y₂ := by
      simpa [AField, matrixToCLM] using hEq
    exact hA_fullColumnRank xBar hEq'
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        (fun t : ℕ ↦ method.iterate (κ t))
        xBar
        AField
        hIterateTendsto
        hAFieldCont
        hAstar with
    ⟨γ, hγ_pos, K, hγTail⟩
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro t ht lam
  have hJacobianEq :
      method.constraintJacobian (method.iterate (κ t)) =
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.iterate (κ t)))).toContinuousLinearMap := by
    ext y i
    calc
      (method.constraintJacobian (method.iterate (κ t)) y) i =
          (problem.constraintGradientCombination (method.iterate (κ t)) y) i := by
            exact congrArg (fun v : Point n ↦ v i) (hConstraintJacobianRaw _ y)
      _ =
          (Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate (κ t))) y) i := by
            simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
              EqualityConstrainedProblem.constraintGradientMatrix_apply,
              Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]
  simpa [AField, matrixToCLM, hJacobianEq] using hγTail ht lam

/-
The next helper repeats the full ambient hypothesis list on purpose: it isolates the only
remaining source-style analytic estimate behind one theorem-local statement.
-/
omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the Jacobian action
`Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam` is the same as the canonical
constraint-gradient combination. -/
private lemma constraintGradientMatrixAction_eq_constraintGradientCombination
    (problem : EqualityConstrainedProblem n m)
    (x : Point n)
    (lam : LagrangeNewtonMultiplier m) :
    Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam =
      problem.constraintGradientCombination x lam := by
  -- Compare both vector owners coordinatewise after unfolding the matrix action.
  ext row
  simp [EqualityConstrainedProblem.constraintGradientCombination_eq,
    EqualityConstrainedProblem.constraintGradientMatrix_apply,
    Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, mul_comm]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the Chapter 10 Jacobian of the vector-valued
constraint owner `problem.constraintVector` is exactly the matrix owner
`problem.constraintGradientMatrix`. -/
private lemma problemConstraintJacobian_eq_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (x : Point n) :
    constraintJacobian problem.constraintVector x = problem.constraintGradientMatrix x := by
  -- Both Jacobian owners are defined by the same coordinatewise gradient formula.
  ext row col
  simp [constraintJacobian, EqualityConstrainedProblem.constraintGradientMatrix,
    EqualityConstrainedProblem.constraintVector]

-- Route correction: keep the item-owned bridge API directly in this file so proof rescue does
-- not block on a missing support `.olean` before reaching the live endpoint-defect proof.

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: a finite coordinate sum differentiates by summing the
coordinate derivatives. -/
private theorem hasDerivAt_finSum
    {k : ℕ}
    {F : Fin k → ℝ → ℝ}
    {F' : Fin k → ℝ}
    {s : ℝ}
    (hF : ∀ i : Fin k, HasDerivAt (F i) (F' i) s) :
    HasDerivAt (fun u : ℝ ↦ ∑ i : Fin k, F i u) (∑ i : Fin k, F' i) s := by
  -- Use the statement-facing `fun`-sum form needed by the full-step coordinate expansions.
  simpa using HasDerivAt.fun_sum (u := Finset.univ) (fun i _ ↦ hF i)

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the objective differentiated along the fixed full-step
segment `u ↦ x + u • d` has derivative `⟪∇f, d⟫`. -/
theorem fullStepObjectiveTerm_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (x d : Point n) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ problem.objective (x + u • d))
      (inner ℝ (gradient problem.objective (x + s • d)) d)
      s := by
  have hGrad :
      HasGradientAt
        problem.objective
        (gradient problem.objective (x + s • d))
        (x + s • d) := by
    -- A `C¹` objective has the expected Euclidean gradient at every segment point.
    exact ((hObjectiveC1.contDiffAt).differentiableAt (by norm_num)).hasGradientAt
  have hLine :
      HasDerivAt (fun u : ℝ ↦ x + u • d) d s := by
    have hSmul :
        HasDerivAt (fun u : ℝ ↦ u • d) ((1 : ℝ) • d) s := by
      simpa using (hasDerivAt_id' s).smul_const d
    -- Differentiate the affine full-step trace once.
    simpa using hSmul.const_add x
  have hComp :
      HasDerivAt
        (fun u : ℝ ↦ problem.objective (x + u • d))
        (inner ℝ (gradient problem.objective (x + s • d)) d)
        s := by
    -- Compose the objective with the affine segment and read off the gradient pairing.
    have hCompRaw :
        HasDerivAt
          (problem.objective ∘ fun u : ℝ ↦ x + u • d)
          (inner ℝ (gradient problem.objective (x + s • d)) d)
          s := by
      simpa using hGrad.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hLine) (hy := rfl)
    convert hCompRaw using 1
    funext u
    rfl
  simpa using hComp

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the `i`th scalar constraint differentiated along the
fixed full-step segment `u ↦ x + u • d` has derivative `⟪∇c_i, d⟫`. -/
theorem fullStepConstraintComponent_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    {i : Fin m}
    (hConstraintC1 : ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ problem.constraint i (x + u • d))
      (inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
      s := by
  have hGrad :
      HasGradientAt
        (problem.constraint i)
        (gradient (problem.constraint i) (x + s • d))
        (x + s • d) := by
    -- A `C¹` scalar constraint has the expected Euclidean gradient at every segment point.
    exact ((hConstraintC1.contDiffAt).differentiableAt (by norm_num)).hasGradientAt
  have hLine :
      HasDerivAt (fun u : ℝ ↦ x + u • d) d s := by
    have hSmul :
        HasDerivAt (fun u : ℝ ↦ u • d) ((1 : ℝ) • d) s := by
      simpa using (hasDerivAt_id' s).smul_const d
    -- Differentiate the affine full-step trace once.
    simpa using hSmul.const_add x
  have hComp :
      HasDerivAt
        (fun u : ℝ ↦ problem.constraint i (x + u • d))
        (inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
        s := by
    -- Compose the scalar constraint with the affine segment and read off the gradient pairing.
    have hCompRaw :
        HasDerivAt
          ((problem.constraint i) ∘ fun u : ℝ ↦ x + u • d)
          (inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
          s := by
      simpa using hGrad.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hLine) (hy := rfl)
    convert hCompRaw using 1
    funext u
    rfl
  simpa using hComp

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: any `C¹` scalar field differentiated along an affine
line `u ↦ x + u • d` has derivative `⟪∇f, d⟫`. -/
private theorem affineLine_hasDerivAt_of_contDiff
    {f : Point n → ℝ}
    (hF : ContDiff ℝ 1 f)
    (x d : Point n) (s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦ f (x + u • d))
      (inner ℝ (gradient f (x + s • d)) d)
      s := by
  have hGrad :
      HasGradientAt f (gradient f (x + s • d)) (x + s • d) := by
    -- A `C¹` scalar field has the expected Euclidean gradient at every point on the traced line.
    exact ((hF.contDiffAt).differentiableAt (by norm_num)).hasGradientAt
  have hLine :
      HasDerivAt (fun u : ℝ ↦ x + u • d) d s := by
    have hSmul :
        HasDerivAt (fun u : ℝ ↦ u • d) ((1 : ℝ) • d) s := by
      simpa using (hasDerivAt_id' s).smul_const d
    -- Differentiate the affine trace once and then compose with `f`.
    simpa using hSmul.const_add x
  have hComp :
      HasDerivAt
        (fun u : ℝ ↦ f (x + u • d))
        (inner ℝ (gradient f (x + s • d)) d)
        s := by
    have hCompRaw :
        HasDerivAt
          (f ∘ fun u : ℝ ↦ x + u • d)
          (inner ℝ (gradient f (x + s • d)) d)
          s := by
      simpa using hGrad.hasFDerivAt.comp_hasDerivAt_of_eq (hf := hLine) (hy := rfl)
    convert hCompRaw using 1
    funext u
    rfl
  simpa using hComp

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the affine-multiplier summand of the fixed full-step
profile has the explicit product-rule derivative obtained by differentiating each scalar
constraint coordinate. -/
theorem fullStepAffineMultiplierTerm_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (s : ℝ)
    (lambdaX deltaLambda : EuclideanSpace ℝ (Fin m)) :
    HasDerivAt
      (fun u : ℝ ↦
        -dotProduct
          (lambdaX + u • deltaLambda)
          (problem.constraintVector (x + u • d)))
      (∑ i : Fin m,
        -(deltaLambda i * problem.constraint i (x + s • d) +
            (lambdaX i + s * deltaLambda i) *
              inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
      s := by
  have hCoord :
      ∀ i : Fin m,
        HasDerivAt
          (fun u : ℝ ↦
            -((lambdaX i + u * deltaLambda i) *
              problem.constraint i (x + u • d)))
          (-(deltaLambda i * problem.constraint i (x + s • d) +
              (lambdaX i + s * deltaLambda i) *
                inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
          s := by
    intro i
    have hAffine :
        HasDerivAt (fun u : ℝ ↦ lambdaX i + u * deltaLambda i) (deltaLambda i) s := by
      -- Differentiate the affine multiplier interpolation coordinatewise.
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        (((hasDerivAt_id' s).mul_const (deltaLambda i)).const_add (lambdaX i))
    have hConstraint :
        HasDerivAt
          (fun u : ℝ ↦ problem.constraint i (x + u • d))
          (inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
          s :=
      fullStepConstraintComponent_hasDerivAt problem (hConstraintC1 i) x d s
    -- Apply the product rule to the frozen multiplier profile and the scalar constraint trace.
    change
      HasDerivAt
        (-((fun u : ℝ ↦ lambdaX i + u * deltaLambda i) *
            fun u : ℝ ↦ problem.constraint i (x + u • d)))
        (-(deltaLambda i * problem.constraint i (x + s • d) +
            (lambdaX i + s * deltaLambda i) *
              inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
        s
    simpa using (hAffine.mul hConstraint).neg
  have hSum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ i : Fin m,
            -((lambdaX i + u * deltaLambda i) * problem.constraint i (x + u • d)))
        (∑ i : Fin m,
          -(deltaLambda i * problem.constraint i (x + s • d) +
              (lambdaX i + s * deltaLambda i) *
                inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
        s :=
    hasDerivAt_finSum hCoord
  -- Rewrite the dot product into the coordinate sum used by the derivative helper.
  change
    HasDerivAt
      (fun u : ℝ ↦
        -∑ i : Fin m, (lambdaX i + u * deltaLambda i) * problem.constraint i (x + u • d))
      (∑ i : Fin m,
        -(deltaLambda i * problem.constraint i (x + s • d) +
            (lambdaX i + s * deltaLambda i) *
              inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
      s
  simpa [dotProduct, EqualityConstrainedProblem.constraintVector, Finset.sum_neg_distrib]
    using hSum

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: subtracting the affine-multiplier derivatives at `α`
and at `0` isolates the endpoint-cancelled constraint increment and the explicit full-step
remainder in coordinate form. -/
theorem fullStepAffineMultiplierTerm_deriv_sub_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (α : ℝ)
    (lambdaX deltaLambda : EuclideanSpace ℝ (Fin m)) :
    let h : ℝ → ℝ := fun u : ℝ ↦
      -dotProduct
        (lambdaX + u • deltaLambda)
        (problem.constraintVector (x + u • d))
    deriv h α - deriv h 0 =
      ∑ i : Fin m,
        -(deltaLambda i *
              (problem.constraint i (x + α • d) - problem.constraint i x) +
            lambdaX i *
              (inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
                inner ℝ (gradient (problem.constraint i) x) d) +
            α * deltaLambda i *
              inner ℝ (gradient (problem.constraint i) (x + α • d)) d) := by
  change
      deriv
          (fun u : ℝ ↦
            -dotProduct
              (lambdaX + u • deltaLambda)
              (problem.constraintVector (x + u • d)))
          α -
      deriv
          (fun u : ℝ ↦
            -dotProduct
              (lambdaX + u • deltaLambda)
              (problem.constraintVector (x + u • d)))
          0 =
      ∑ i : Fin m,
        -(deltaLambda i *
              (problem.constraint i (x + α • d) - problem.constraint i x) +
            lambdaX i *
              (inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
                inner ℝ (gradient (problem.constraint i) x) d) +
            α * deltaLambda i *
              inner ℝ (gradient (problem.constraint i) (x + α • d)) d)
  have hα :
      HasDerivAt
        (fun u : ℝ ↦
          -dotProduct
            (lambdaX + u • deltaLambda)
            (problem.constraintVector (x + u • d)))
        (∑ i : Fin m,
          -(deltaLambda i * problem.constraint i (x + α • d) +
              (lambdaX i + α * deltaLambda i) *
                inner ℝ (gradient (problem.constraint i) (x + α • d)) d))
        α :=
    fullStepAffineMultiplierTerm_hasDerivAt problem hConstraintC1 x d α lambdaX deltaLambda
  have h0 :
      HasDerivAt
        (fun u : ℝ ↦
          -dotProduct
            (lambdaX + u • deltaLambda)
            (problem.constraintVector (x + u • d)))
        (∑ i : Fin m,
          -(deltaLambda i * problem.constraint i x +
              lambdaX i * inner ℝ (gradient (problem.constraint i) x) d))
        0 := by
    simpa using
      fullStepAffineMultiplierTerm_hasDerivAt problem hConstraintC1 x d 0 lambdaX deltaLambda
  let a : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i * problem.constraint i (x + α • d) +
      (lambdaX i + α * deltaLambda i) *
        inner ℝ (gradient (problem.constraint i) (x + α • d)) d
  let b : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i * problem.constraint i x +
      lambdaX i * inner ℝ (gradient (problem.constraint i) x) d
  let c : Fin m → ℝ := fun i : Fin m ↦
    deltaLambda i * (problem.constraint i (x + α • d) - problem.constraint i x) +
      lambdaX i *
        (inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
          inner ℝ (gradient (problem.constraint i) x) d) +
      α * deltaLambda i *
        inner ℝ (gradient (problem.constraint i) (x + α • d)) d
  let na : Fin m → ℝ := fun i : Fin m ↦ -(a i)
  let nb : Fin m → ℝ := fun i : Fin m ↦ -(b i)
  -- Evaluate the derivative formula at `α` and `0`, then collect the coordinatewise remainder.
  rw [hα.deriv, h0.deriv]
  change (∑ i : Fin m, na i) - (∑ i : Fin m, nb i) = ∑ i : Fin m, -(c i)
  calc
    (∑ i : Fin m, na i) - (∑ i : Fin m, nb i)
      = (∑ i : Fin m, (na i - nb i)) := by
          rw [Finset.sum_sub_distrib]
    _ = (∑ i : Fin m, -(c i)) := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          dsimp [na, nb, a, b, c]
          ring

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the quadratic-penalty summand of the fixed full-step
profile differentiates to `σ` times the coordinatewise constraint-gradient kernel. -/
theorem fullStepQuadraticPenaltyTerm_hasDerivAt
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (σ s : ℝ) :
    HasDerivAt
      (fun u : ℝ ↦
        ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ))
      (σ *
        ∑ i : Fin m,
          problem.constraint i (x + s • d) *
            inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
      s := by
  have hCoord :
      ∀ i : Fin m,
        HasDerivAt
          (fun u : ℝ ↦
            ((1 / 2 : ℝ) * σ) *
              (problem.constraint i (x + u • d) * problem.constraint i (x + u • d)))
          (σ *
            (problem.constraint i (x + s • d) *
              inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
          s := by
    intro i
    have hConstraint :
        HasDerivAt
          (fun u : ℝ ↦ problem.constraint i (x + u • d))
          (inner ℝ (gradient (problem.constraint i) (x + s • d)) d)
          s :=
      fullStepConstraintComponent_hasDerivAt problem (hConstraintC1 i) x d s
    -- Differentiate the coordinate square by viewing it as a product with itself.
    have hSquare := hConstraint.mul hConstraint
    have hScaled :
        HasDerivAt
          (fun u : ℝ ↦
            ((1 / 2 : ℝ) * σ) *
              (problem.constraint i (x + u • d) * problem.constraint i (x + u • d)))
          (((1 / 2 : ℝ) * σ) *
            (inner ℝ (gradient (problem.constraint i) (x + s • d)) d *
                problem.constraint i (x + s • d) +
              problem.constraint i (x + s • d) *
                inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
      s := by
      -- Scale the derivative by the fixed penalty prefactor.
      simpa using hSquare.const_mul (((1 / 2 : ℝ) * σ))
    convert hScaled using 1
    · ring
  have hSum :
      HasDerivAt
        (fun u : ℝ ↦
          ∑ i : Fin m,
            ((1 / 2 : ℝ) * σ) *
              (problem.constraint i (x + u • d) * problem.constraint i (x + u • d)))
        (∑ i : Fin m,
          σ *
            (problem.constraint i (x + s • d) *
              inner ℝ (gradient (problem.constraint i) (x + s • d)) d))
        s :=
    hasDerivAt_finSum hCoord
  -- Rewrite the quadratic penalty term into the coordinate-square sum.
  convert hSum using 1
  · funext u
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
    simp [EqualityConstrainedProblem.constraintVector, pow_two]
  · rw [Finset.mul_sum]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: subtracting the quadratic-penalty derivatives at `α`
and at `0` leaves one explicit fixed full-step kernel difference. -/
theorem fullStepQuadraticPenaltyTerm_deriv_sub_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (x d : Point n) (σ α : ℝ) :
    let q : ℝ → ℝ := fun u : ℝ ↦
      ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ)
    deriv q α - deriv q 0 =
      σ *
        ∑ i : Fin m,
          (problem.constraint i (x + α • d) *
              inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
  change
      deriv
          (fun u : ℝ ↦
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ))
          α -
        deriv
          (fun u : ℝ ↦
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ))
          0 =
      σ *
        ∑ i : Fin m,
          (problem.constraint i (x + α • d) *
              inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d)
  have hα :
      HasDerivAt
        (fun u : ℝ ↦
          ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ))
        (σ *
          ∑ i : Fin m,
            problem.constraint i (x + α • d) *
              inner ℝ (gradient (problem.constraint i) (x + α • d)) d)
        α :=
    fullStepQuadraticPenaltyTerm_hasDerivAt problem hConstraintC1 x d σ α
  have h0 :
      HasDerivAt
        (fun u : ℝ ↦
          ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + u • d)‖ ^ (2 : ℕ))
        (σ *
          ∑ i : Fin m,
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d)
        0 := by
    simpa using fullStepQuadraticPenaltyTerm_hasDerivAt problem hConstraintC1 x d σ 0
  -- Evaluate both derivative formulas and fold the difference into one coordinate sum.
  rw [hα.deriv, h0.deriv]
  calc
    σ * ∑ i : Fin m,
        problem.constraint i (x + α • d) *
          inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
        σ * ∑ i : Fin m,
          problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d
      =
        σ *
          ((∑ i : Fin m,
              problem.constraint i (x + α • d) *
                inner ℝ (gradient (problem.constraint i) (x + α • d)) d) -
            ∑ i : Fin m,
              problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
          ring
    _ =
        σ *
          ∑ i : Fin m,
            (problem.constraint i (x + α • d) *
                inner ℝ (gradient (problem.constraint i) (x + α • d)) d -
              problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d) := by
          rw [Finset.sum_sub_distrib]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the multiplier-weighted base-point gradient sum is the
canonical transpose-action pairing `λ · (A(x)ᵀ d)`. -/
private theorem fullStepBaseGradientPairing_eq
    (problem : EqualityConstrainedProblem n m)
    (x d : Point n)
    (lam : LagrangeNewtonMultiplier m) :
    ∑ i : Fin m, lam i * inner ℝ (gradient (problem.constraint i) x) d =
      dotProduct lam (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
  -- Expand both sides to the same coordinate sum before commuting the two finite sums.
  have hCoord :
      ∀ i : Fin m,
        fderiv ℝ (problem.constraint i) x d =
          ∑ y : Fin n, d y * (gradient (problem.constraint i) x) y := by
    intro i
    calc
      fderiv ℝ (problem.constraint i) x d = inner ℝ (gradient (problem.constraint i) x) d := by
        rw [← inner_gradient_left (𝕜 := ℝ) (f := problem.constraint i) (x := x) (y := d)]
      _ = ∑ y : Fin n, d y * (gradient (problem.constraint i) x) y := by
            rw [PiLp.inner_apply]
            simp
  calc
    ∑ i : Fin m, lam i * inner ℝ (gradient (problem.constraint i) x) d
        = ∑ i : Fin m, lam i * fderiv ℝ (problem.constraint i) x d := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            rw [inner_gradient_left]
    _ = ∑ i : Fin m, lam i * ∑ y : Fin n, d y * (gradient (problem.constraint i) x) y := by
          refine Finset.sum_congr rfl ?_
          intro i hi
          rw [hCoord i]
    _ = dotProduct lam (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
          simp [dotProduct, EqualityConstrainedProblem.constraintGradientMatrix_apply,
            Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, Finset.mul_sum,
            mul_left_comm, mul_comm]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the constraint-vector-weighted base-point gradient sum is
the canonical pairing `c(x) · (A(x)ᵀ d)`. -/
private theorem fullStepConstraintGradientPairing_eq
    (problem : EqualityConstrainedProblem n m)
    (x d : Point n) :
    ∑ i : Fin m, problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d =
      dotProduct
        (problem.constraintVector x)
        (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
  -- Specialize the multiplier pairing to the constraint vector itself.
  simpa [EqualityConstrainedProblem.constraintVector] using
    fullStepBaseGradientPairing_eq problem x d (problem.constraintVector x)

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the fixed full-step penalty profile has an explicit
derivative at `α = 0` in the transpose-action spelling needed by stage feasibility. -/
private theorem fullStepTrialPath_deriv_zero_eq
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n)
    (σ : ℝ) :
    deriv
        (fun α : ℝ ↦
          smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α)
        0 =
      inner ℝ (gradient problem.objective x) d -
        dotProduct
          (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d) -
            fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
          (problem.constraintVector x) -
        dotProduct
          (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
          (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) +
        σ *
          dotProduct
            (problem.constraintVector x)
            (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
  let lambdaX : EuclideanSpace ℝ (Fin m) :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let lambdaTrial : EuclideanSpace ℝ (Fin m) :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
  let deltaLambda : EuclideanSpace ℝ (Fin m) := lambdaTrial - lambdaX
  let obj : ℝ → ℝ := fun α : ℝ ↦ problem.objective (x + α • d)
  let aff : ℝ → ℝ := fun α : ℝ ↦
    -dotProduct (lambdaX + α • deltaLambda) (problem.constraintVector (x + α • d))
  let quad : ℝ → ℝ := fun α : ℝ ↦
    ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + α • d)‖ ^ (2 : ℕ)
  have hObj :
      HasDerivAt obj (inner ℝ (gradient problem.objective x) d) 0 := by
    -- Differentiate the objective along the fixed full-step segment at the base point.
    simpa [obj] using fullStepObjectiveTerm_hasDerivAt problem hObjectiveC1 x d 0
  have hAff :
      HasDerivAt aff
        (∑ i : Fin m,
          -(deltaLambda i * problem.constraint i x +
              lambdaX i * inner ℝ (gradient (problem.constraint i) x) d))
        0 := by
    -- The affine multiplier branch already carries the needed product-rule derivative.
    simpa [aff, lambdaX, deltaLambda] using
      fullStepAffineMultiplierTerm_hasDerivAt problem hConstraintC1 x d 0 lambdaX deltaLambda
  have hQuad :
      HasDerivAt quad
        (σ *
          ∑ i : Fin m,
            problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d)
        0 := by
    -- The quadratic branch is already normalized to the coordinatewise constraint-gradient sum.
    simpa [quad] using fullStepQuadraticPenaltyTerm_hasDerivAt problem hConstraintC1 x d σ 0
  have hSplit :
      (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α) =
        obj + (aff + quad) := by
    -- Keep the full-step profile in one explicit spelling before taking the derivative.
    funext α
    rw [smoothExactPenaltyTrialPath_eq]
    dsimp [obj, aff, quad, lambdaX, lambdaTrial, deltaLambda]
    simp [one_smul, sub_eq_add_neg]
    ring_nf
  have hDerivSplit :
      deriv (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α) 0 =
        inner ℝ (gradient problem.objective x) d +
          (∑ i : Fin m,
            -(deltaLambda i * problem.constraint i x +
                lambdaX i * inner ℝ (gradient (problem.constraint i) x) d)) +
          σ *
            ∑ i : Fin m,
              problem.constraint i x * inner ℝ (gradient (problem.constraint i) x) d := by
    -- Differentiate the objective, affine, and quadratic pieces once and recombine them.
    rw [hSplit]
    simpa [obj, aff, quad, add_assoc] using (hObj.add (hAff.add hQuad)).deriv
  have hAffinePairing :
      (∑ i : Fin m,
        -(deltaLambda i * problem.constraint i x +
            lambdaX i * inner ℝ (gradient (problem.constraint i) x) d)) =
        -dotProduct deltaLambda (problem.constraintVector x) -
          dotProduct
            lambdaX
            (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
    -- Separate the two affine pieces and rewrite each in the transpose-action spelling.
    calc
      (∑ i : Fin m,
        -(deltaLambda i * problem.constraint i x +
            lambdaX i * inner ℝ (gradient (problem.constraint i) x) d))
          =
            -∑ i : Fin m, deltaLambda i * problem.constraint i x -
              ∑ i : Fin m, lambdaX i * inner ℝ (gradient (problem.constraint i) x) d := by
                rw [Finset.sum_neg_distrib, Finset.sum_add_distrib]
                ring
      _ = -dotProduct deltaLambda (problem.constraintVector x) -
            ∑ i : Fin m, lambdaX i * inner ℝ (gradient (problem.constraint i) x) d := by
              simp [dotProduct, EqualityConstrainedProblem.constraintVector]
      _ = -dotProduct deltaLambda (problem.constraintVector x) -
            dotProduct
              lambdaX
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
              rw [fullStepBaseGradientPairing_eq problem x d lambdaX]
  -- Replace the remaining coordinate sums by the transpose-action pairings.
  calc
    deriv (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α) 0
        =
          inner ℝ (gradient problem.objective x) d +
            (-dotProduct deltaLambda (problem.constraintVector x) -
              dotProduct
                lambdaX
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d)) +
            σ *
              dotProduct
                (problem.constraintVector x)
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
          rw [hDerivSplit, hAffinePairing, fullStepConstraintGradientPairing_eq problem x d]
    _ =
        inner ℝ (gradient problem.objective x) d -
          dotProduct deltaLambda (problem.constraintVector x) -
          dotProduct
            lambdaX
            (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) +
          σ *
            dotProduct
              (problem.constraintVector x)
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
            ring
    _ =
        inner ℝ (gradient problem.objective x) d -
          dotProduct
            (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d) -
              fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
            (problem.constraintVector x) -
          dotProduct
            (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
            (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) +
          σ *
            dotProduct
              (problem.constraintVector x)
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
          simp [lambdaX, lambdaTrial, deltaLambda]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the post-stage-feasibility multiplier contribution
combines the base multiplier pairing and the half-weighted delta pairing into the single
frozen-endpoint pairing. -/
private theorem baseAndDeltaConstraintPairing_halfRegroup
    (lambdaX lambdaTrial c : LagrangeNewtonMultiplier m) :
    dotProduct lambdaX c +
      (1 / 2 : ℝ) * (dotProduct (lambdaTrial - lambdaX) c - dotProduct lambdaX c) =
        (1 / 2 : ℝ) * dotProduct lambdaTrial c := by
  -- Expand the delta multiplier once and collect the scalar coefficients.
  simp [dotProduct, sub_eq_add_neg, add_mul, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  ring

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: after substituting the stage-feasibility equation
`A(x)ᵀ d = -c(x)`, the normalized full-step endpoint defect is exactly the frozen-endpoint
exact-penalty difference plus the endpoint quadratic penalty residual. -/
theorem fullStepEndpointDefect_eq_coupledSecondOrderRemainder
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n)
    (σ : ℝ)
    (hStageFeasible :
      Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d =
        -problem.constraintVector x) :
    let lambdaX := fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
    let lambdaTrial :=
      fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
    let _deltaLambda := lambdaTrial - lambdaX
    let g : ℝ → ℝ := fun α : ℝ ↦
      smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α
    (g 1 - g 0) - (1 / 2 : ℝ) * deriv g 0 =
      (problem.objective (x + d) - dotProduct lambdaTrial (problem.constraintVector (x + d)) -
          (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective x) d -
            dotProduct lambdaTrial
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d)) +
        ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
  let lambdaX : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x
  let lambdaTrial : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
  let deltaLambda : LagrangeNewtonMultiplier m := lambdaTrial - lambdaX
  have hTrial :
      smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ 1 =
        problem.objective (x + d) -
          dotProduct lambdaTrial (problem.constraintVector (x + d)) +
          ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
    -- Expand the full-step endpoint `g 1` and collapse the interpolated multiplier to
    -- the frozen trial multiplier.
    rw [smoothExactPenaltyTrialPath_eq]
    simp [lambdaTrial]
  have hBase :
      smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ 0 =
        problem.objective x -
          dotProduct lambdaX (problem.constraintVector x) +
          ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector x‖ ^ (2 : ℕ) := by
    -- Expand the base endpoint `g 0` in the same spelling world.
    rw [smoothExactPenaltyTrialPath_eq]
    simp [lambdaX]
  have hDeriv :
      deriv
          (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α)
          0 =
        inner ℝ (gradient problem.objective x) d -
          dotProduct deltaLambda (problem.constraintVector x) -
          dotProduct
            lambdaX
            (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) +
          σ *
            dotProduct
              (problem.constraintVector x)
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
    -- Reuse the already-normalized derivative interface without reopening the calculus.
    simpa [lambdaX, lambdaTrial, deltaLambda] using
      fullStepTrialPath_deriv_zero_eq
        problem
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        x
        d
        σ
  have hConstraintSelf :
      dotProduct (problem.constraintVector x) (problem.constraintVector x) =
        ‖problem.constraintVector x‖ ^ (2 : ℕ) := by
    -- The Euclidean dot product of the constraint vector with itself is exactly `‖c(x)‖²`.
    simpa [dotProduct, pow_two] using
      (EuclideanSpace.real_norm_sq_eq (x := problem.constraintVector x)).symm
  have hDerivFeasible :
      deriv
          (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α)
          0 =
        inner ℝ (gradient problem.objective x) d -
          dotProduct deltaLambda (problem.constraintVector x) +
          dotProduct lambdaX (problem.constraintVector x) -
          σ * ‖problem.constraintVector x‖ ^ (2 : ℕ) := by
    -- Spend the stage-feasibility equation only on the transpose-action pairings.
    rw [hDeriv, hStageFeasible]
    simp [dotProduct_neg, hConstraintSelf]
    ring
  have hScalar :
      dotProduct lambdaX (problem.constraintVector x) +
        (1 / 2 : ℝ) *
          (dotProduct deltaLambda (problem.constraintVector x) -
            dotProduct lambdaX (problem.constraintVector x)) =
        (1 / 2 : ℝ) * dotProduct lambdaTrial (problem.constraintVector x) := by
    -- Regroup the remaining scalar multiplier terms into the frozen trial multiplier.
    simpa [deltaLambda] using
      baseAndDeltaConstraintPairing_halfRegroup
        lambdaX
        lambdaTrial
        (problem.constraintVector x)
  -- Route correction: keep the derivative normalization and stage-feasibility transport fixed,
  -- then finish by one exact scalar regrouping instead of reopening coordinate sums.
  change
    (smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ 1 -
        smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ 0) -
      (1 / 2 : ℝ) *
        deriv (fun α : ℝ ↦ smoothExactPenaltyTrialPath problem pseudoinverseField x d 1 σ α) 0 =
      (problem.objective (x + d) - dotProduct lambdaTrial (problem.constraintVector (x + d)) -
          (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective x) d -
            dotProduct lambdaTrial
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d)) +
        ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ)
  rw [hTrial, hBase, hDerivFeasible, hStageFeasible]
  simp [dotProduct_neg]
  have hFinal :
      ((problem.objective (x + d) -
              dotProduct lambdaTrial (problem.constraintVector (x + d)) +
              ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ)) -
            (problem.objective x - dotProduct lambdaX (problem.constraintVector x) +
              ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector x‖ ^ (2 : ℕ))) -
          (1 / 2 : ℝ) *
            ((fderiv ℝ problem.objective x) d -
              dotProduct deltaLambda (problem.constraintVector x) +
              dotProduct lambdaX (problem.constraintVector x) -
              σ * ‖problem.constraintVector x‖ ^ (2 : ℕ)) =
        (problem.objective (x + d) -
              dotProduct lambdaTrial (problem.constraintVector (x + d)) -
              (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
            (1 / 2 : ℝ) *
              ((fderiv ℝ problem.objective x) d +
                dotProduct lambdaTrial (problem.constraintVector x)) +
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
    calc
      _ =
        problem.objective (x + d) -
            dotProduct lambdaTrial (problem.constraintVector (x + d)) -
            problem.objective x +
            (dotProduct lambdaX (problem.constraintVector x) +
              (1 / 2 : ℝ) *
                (dotProduct deltaLambda (problem.constraintVector x) -
                  dotProduct lambdaX (problem.constraintVector x))) -
            (1 / 2 : ℝ) * (fderiv ℝ problem.objective x) d +
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
              ring
      _ =
        problem.objective (x + d) -
            dotProduct lambdaTrial (problem.constraintVector (x + d)) -
            problem.objective x +
            (1 / 2 : ℝ) * dotProduct lambdaTrial (problem.constraintVector x) -
            (1 / 2 : ℝ) * (fderiv ℝ problem.objective x) d +
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
              rw [hScalar]
      _ =
        (problem.objective (x + d) -
              dotProduct lambdaTrial (problem.constraintVector (x + d)) -
              (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
            (1 / 2 : ℝ) *
              ((fderiv ℝ problem.objective x) d +
                dotProduct lambdaTrial (problem.constraintVector x)) +
            ((1 / 2 : ℝ) * σ) * ‖problem.constraintVector (x + d)‖ ^ (2 : ℕ) := by
              ring
  simpa [one_div] using hFinal

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: Fletcher's multiplier estimate satisfies the normal
equation `A(x)ᵀ A(x) λ(x) = A(x)ᵀ ∇f(x)` at every base point. -/
theorem fletcherMultiplierEstimateNormalEquation
    (problem : EqualityConstrainedProblem n m)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    (x : Point n) :
    Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
        (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x) =
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose)
        (gradient problem.objective x) := by
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same canonical Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A, problemConstraintJacobian_eq_constraintGradientMatrix
      problem x] using hPseudoInv x
  -- Rewrite Fletcher's multiplier through the Chapter 10 pseudoinverse formula and collapse
  -- the normal matrix once with the Penrose identity.
  calc
    Matrix.toEuclideanLin
        (((A x).transpose * A x))
        (fletcherMultiplierEstimate1023 problem.objective pseudoinverseField x)
        = Matrix.toEuclideanLin
            (((A x).transpose * A x) * pseudoinverseField x)
            (gradient problem.objective x) := by
              rw [fletcherMultiplierEstimate1023_apply, ← toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin ((A x).transpose) (gradient problem.objective x) := by
          rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
    _ = Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x) := by
            rfl

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: fixing the pseudoinverse field from `method.isFor`
packages the full-step profile transport at inner index `0` into one spelling world. -/
theorem fullStepProfileTransportFixedField
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPhi :
      ∀ k i : ℕ, ∀ α : ℝ,
        method.phi k i (α * method.beta k i) =
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate k)
            (method.searchDirection k)
            (method.beta k i)
            (method.sigma k i)
            α)
    {k : ℕ}
    (hk : 1 ≤ k)
    (hNotTerminated : ¬ method.terminatedAt k)
    (hSigma0 : method.sigma k 0 = method.initialSigma) :
    let g : ℝ → ℝ := fun α : ℝ ↦
      smoothExactPenaltyTrialPath
        problem
        pseudoinverseField
        (method.iterate k)
        (method.searchDirection k)
        1
        method.initialSigma
        α
    method.phi k 0 1 = g 1 ∧
      method.phi k 0 0 = g 0 ∧
      HasDerivAt g (method.phiDerivAtZero k 0) 0 := by
  let g : ℝ → ℝ := fun α : ℝ ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      (method.iterate k)
      (method.searchDirection k)
      1
      method.initialSigma
      α
  have hPath : ∀ α : ℝ, method.phi k 0 α = g α := by
    intro α
    -- Normalize the stage-`(k,0)` profile to the fixed full-step path.
    simpa [g, method.beta_zero_at hk hNotTerminated, hSigma0, one_mul] using hPhi k 0 α
  have hFun : method.phi k 0 = g := by
    funext α
    exact hPath α
  have hDeriv :
      HasDerivAt (method.phi k 0) (method.phiDerivAtZero k 0) 0 :=
    method.phiHasDerivAtZero_at k 0
  refine ⟨?_, ?_, ?_⟩
  · -- The endpoint `α = 1` is already the full trial-step value in the fixed profile.
    simpa [g] using hPath 1
  · -- The endpoint `α = 0` is the Stage-3 base value in the same profile.
    simpa [g] using hPath 0
  · -- Transport the recorded derivative through the fixed-profile identity.
    simpa [hFun] using hDeriv

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: pointwise `C¹` regularity rewrites the equality-only
Lagrangian gradient as `∇ f(x) - A(x) λ`. -/
private lemma gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
    (problem : EqualityConstrainedProblem n m)
    (x : Point n)
    (lam : LagrangeNewtonMultiplier m)
    (hObjectiveC1At : ContDiffAt ℝ 1 problem.objective x)
    (hConstraintC1At : ∀ i : Fin m, ContDiffAt ℝ 1 (problem.constraint i) x) :
    gradient (fun y : Point n ↦ problem.lagrangian y lam) x =
      gradient problem.objective x -
        Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam := by
  let bridge := problem.toStandardPenaltyProblem.toConstrainedOptimizationProblem
  have hToLp : ContDiffAt ℝ 1 (WithLp.toLp 2 : (Fin n → ℝ) → Point n) x.ofLp :=
    PiLp.contDiff_toLp.contDiffAt
  have hBridgeData :
      ContDiffAt ℝ 1 bridge.objective x.ofLp ∧
        ∀ i, ContDiffAt ℝ 1 (bridge.constraint i) x.ofLp := by
    constructor
    · -- The transported objective is the source objective precomposed with `toLp`.
      change ContDiffAt ℝ 1 (problem.objective ∘ WithLp.toLp 2) x.ofLp
      simpa [bridge, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        hObjectiveC1At.comp x.ofLp hToLp
    · intro i
      -- Each transported equality constraint is the original one precomposed with `toLp`.
      change ContDiffAt ℝ 1 (problem.constraint i ∘ WithLp.toLp 2) x.ofLp
      simpa [bridge, Function.comp, StandardPenaltyProblem.toConstrainedOptimizationProblem] using
        (hConstraintC1At i).comp x.ofLp hToLp
  have hObjectiveDiff :
      DifferentiableAt ℝ bridge.objective x.ofLp :=
    hBridgeData.1.differentiableAt (by norm_num)
  have hConstraintGradients :
      bridge.HasConstraintGradientsAt x.ofLp := by
    intro i
    exact (hBridgeData.2 i).differentiableAt (by norm_num)
  have hGradientEq :=
    ConstrainedOptimizationProblem.gradient_euclideanLagrangian_eq_objective_sub_sum
      bridge x.ofLp lam.ofLp hObjectiveDiff hConstraintGradients
  have hEuclideanObjective :
      bridge.euclideanObjective = problem.objective := by
    funext y
    rfl
  have hEuclideanConstraint :
      ∀ i : Fin m, bridge.euclideanConstraint i = problem.constraint i := by
    intro i
    funext y
    rfl
  rw [hEuclideanObjective] at hGradientEq
  simp_rw [hEuclideanConstraint] at hGradientEq
  have hEuclideanLagrangian :
      bridge.euclideanLagrangian lam.ofLp =
        fun y : Point n ↦ problem.lagrangian y lam := by
    funext y
    have hcoord : WithLp.toLp 2 ((EuclideanSpace.equiv (Fin n) ℝ) y) = y := by
      ext i
      rfl
    -- Expand the Chapter 8 Euclidean Lagrangian through the equality-only bridge.
    rw [ConstrainedOptimizationProblem.euclideanLagrangian_apply,
      ConstrainedOptimizationProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
    simp [bridge, StandardPenaltyProblem.toConstrainedOptimizationProblem,
      EqualityConstrainedProblem.toStandardPenaltyProblem, hcoord]
  rw [hEuclideanLagrangian] at hGradientEq
  -- Rewrite the Chapter 8 identity into the Chapter 12 Jacobian-action surface.
  simpa [bridge, EqualityConstrainedProblem.toStandardPenaltyProblem,
    EqualityConstrainedProblem.lagrangian_eq,
    EqualityConstrainedProblem.constraintGradientCombination_eq,
    constraintGradientMatrixAction_eq_constraintGradientCombination] using hGradientEq

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: freezing Fletcher's trial-endpoint multiplier rewrites the
non-penalty full-step branch as the half-step defect of the corresponding frozen Lagrangian. -/
private lemma fullStepFrozenMultiplierBranch_eq_lagrangianHalfStepDefect
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n) :
    let lamTrial := fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
    ((problem.objective (x + d) - dotProduct lamTrial (problem.constraintVector (x + d)) -
          (problem.objective x - dotProduct lamTrial (problem.constraintVector x))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective x) d -
            dotProduct lamTrial
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d))) =
      (problem.lagrangian (x + d) lamTrial - problem.lagrangian x lamTrial) -
        (1 / 2 : ℝ) *
          inner ℝ (gradient (fun y : Point n ↦ problem.lagrangian y lamTrial) x) d := by
  let lamTrial : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
  have hGrad :
      gradient (fun y : Point n ↦ problem.lagrangian y lamTrial) x =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lamTrial :=
    gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
      problem
      x
      lamTrial
      hObjectiveC1.contDiffAt
      (fun i ↦ (hConstraintC1 i).contDiffAt)
  -- Expand the frozen Lagrangian once and then rewrite its gradient through the canonical
  -- equality-only stationarity surface.
  dsimp [lamTrial]
  rw [EqualityConstrainedProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq, hGrad]
  -- Normalize the frozen Jacobian action to the coordinatewise multiplier-gradient sum.
  rw [inner_sub_left,
    constraintGradientMatrixAction_eq_constraintGradientCombination problem x lamTrial]
  have hPairing :
      dotProduct lamTrial (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
        inner ℝ (problem.constraintGradientCombination x lamTrial) d := by
    calc
      dotProduct lamTrial (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
            ∑ i : Fin m, lamTrial i * inner ℝ (gradient (problem.constraint i) x) d := by
            simpa using (fullStepBaseGradientPairing_eq problem x d lamTrial).symm
      _ = inner ℝ (problem.constraintGradientCombination x lamTrial) d := by
            rw [EqualityConstrainedProblem.constraintGradientCombination_eq, sum_inner]
            refine Finset.sum_congr rfl ?_
            intro i hi
            simp [inner_smul_left, inner_gradient_left]
  have hPairing' :
      dotProduct lamTrial ((problem.constraintGradientMatrix x).transpose.mulVec d.ofLp) =
        inner ℝ (problem.constraintGradientCombination x lamTrial) d := by
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hPairing
  rw [hPairing']
  simp [dotProduct, EqualityConstrainedProblem.constraintVector]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: after substituting the stage-feasibility equation
`A(x)ᵀ d = -c(x)`, the frozen-endpoint branch splits into the fixed-`λ*` stationary half-step
defect and the explicit multiplier-error constraint pairing. -/
private lemma frozenLagrangianBranch_eq_stationaryDefect_sub_multiplierError
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (x d : Point n)
    (lamStar : LagrangeNewtonMultiplier m)
    (hStageFeasible :
      Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d =
        -problem.constraintVector x) :
    let lambdaTrial := fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
    ((problem.objective (x + d) - dotProduct lambdaTrial (problem.constraintVector (x + d)) -
          (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective x) d -
            dotProduct lambdaTrial
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d))) =
      ((problem.lagrangian (x + d) lamStar - problem.lagrangian x lamStar) -
          (1 / 2 : ℝ) *
            inner ℝ (gradient (fun y : Point n ↦ problem.lagrangian y lamStar) x) d) -
        dotProduct
          (lambdaTrial - lamStar)
          (problem.constraintVector (x + d) - (1 / 2 : ℝ) • problem.constraintVector x) := by
  let lambdaTrial : LagrangeNewtonMultiplier m :=
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (x + d)
  have hFrozen :
      ((problem.objective (x + d) - dotProduct lambdaTrial (problem.constraintVector (x + d)) -
            (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
          (1 / 2 : ℝ) *
            (inner ℝ (gradient problem.objective x) d -
              dotProduct lambdaTrial
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d))) =
        (problem.lagrangian (x + d) lambdaTrial - problem.lagrangian x lambdaTrial) -
          (1 / 2 : ℝ) *
            inner ℝ
              (gradient (fun y : Point n ↦ problem.lagrangian y lambdaTrial) x)
              d := by
    -- First pass to the frozen-trial Lagrangian spelling without reopening the large endpoint
    -- decomposition.
    simpa [lambdaTrial] using
      fullStepFrozenMultiplierBranch_eq_lagrangianHalfStepDefect
        problem
        hObjectiveC1
        hConstraintC1
        pseudoinverseField
        x
        d
  have hGradTrial :
      gradient (fun y : Point n ↦ problem.lagrangian y lambdaTrial) x =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lambdaTrial := by
    exact
      gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
        problem
        x
        lambdaTrial
        hObjectiveC1.contDiffAt
        (fun i ↦ (hConstraintC1 i).contDiffAt)
  have hGradStar :
      gradient (fun y : Point n ↦ problem.lagrangian y lamStar) x =
        gradient problem.objective x -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lamStar := by
    exact
      gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
        problem
        x
        lamStar
        hObjectiveC1.contDiffAt
        (fun i ↦ (hConstraintC1 i).contDiffAt)
  -- Keep the scalar regrouping local to this bridge so the main endpoint proof only consumes a
  -- stable normal form.
  dsimp [lambdaTrial]
  calc
    ((problem.objective (x + d) - dotProduct lambdaTrial (problem.constraintVector (x + d)) -
          (problem.objective x - dotProduct lambdaTrial (problem.constraintVector x))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective x) d -
            dotProduct lambdaTrial
              (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d))) =
      (problem.lagrangian (x + d) lambdaTrial - problem.lagrangian x lambdaTrial) -
        (1 / 2 : ℝ) *
          inner ℝ
            (gradient (fun y : Point n ↦ problem.lagrangian y lambdaTrial) x)
            d := hFrozen
    _ = ((problem.lagrangian (x + d) lamStar - problem.lagrangian x lamStar) -
          (1 / 2 : ℝ) * inner ℝ (gradient (fun y : Point n ↦ problem.lagrangian y lamStar) x) d) -
        dotProduct
          (lambdaTrial - lamStar)
          (problem.constraintVector (x + d) - (1 / 2 : ℝ) • problem.constraintVector x) := by
        rw [EqualityConstrainedProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
        rw [hGradTrial, hGradStar]
        rw [inner_sub_left,
          constraintGradientMatrixAction_eq_constraintGradientCombination problem x lambdaTrial,
          constraintGradientMatrixAction_eq_constraintGradientCombination problem x lamStar]
        have hPairingTrial :
            dotProduct lambdaTrial
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
              inner ℝ (problem.constraintGradientCombination x lambdaTrial) d := by
          calc
            dotProduct lambdaTrial
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
              ∑ i : Fin m, lambdaTrial i * inner ℝ (gradient (problem.constraint i) x) d := by
                simpa using (fullStepBaseGradientPairing_eq problem x d lambdaTrial).symm
            _ = inner ℝ (problem.constraintGradientCombination x lambdaTrial) d := by
                rw [EqualityConstrainedProblem.constraintGradientCombination_eq, sum_inner]
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [inner_smul_left, inner_gradient_left]
        have hPairingStar :
            dotProduct lamStar
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
              inner ℝ (problem.constraintGradientCombination x lamStar) d := by
          calc
            dotProduct lamStar
                (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) =
              ∑ i : Fin m, lamStar i * inner ℝ (gradient (problem.constraint i) x) d := by
                simpa using (fullStepBaseGradientPairing_eq problem x d lamStar).symm
            _ = inner ℝ (problem.constraintGradientCombination x lamStar) d := by
                rw [EqualityConstrainedProblem.constraintGradientCombination_eq, sum_inner]
                refine Finset.sum_congr rfl ?_
                intro i hi
                simp [inner_smul_left, inner_gradient_left]
        have hTrialStageTerm :
            inner ℝ (gradient problem.objective x) d -
                inner ℝ (problem.constraintGradientCombination x lambdaTrial) d =
              inner ℝ (gradient problem.objective x) d +
                dotProduct lambdaTrial (problem.constraintVector x) := by
          -- Substitute the stage-feasibility equation into the frozen trial pairing once.
          calc
            inner ℝ (gradient problem.objective x) d -
                inner ℝ (problem.constraintGradientCombination x lambdaTrial) d =
                inner ℝ (gradient problem.objective x) d -
                  dotProduct lambdaTrial
                    (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
                      rw [← hPairingTrial]
            _ =
                inner ℝ (gradient problem.objective x) d +
                  dotProduct lambdaTrial (problem.constraintVector x) := by
                      rw [hStageFeasible]
                      simp [dotProduct_neg]
        have hStationaryStageTerm :
            inner ℝ (gradient problem.objective x - problem.constraintGradientCombination x lamStar) d =
              inner ℝ (gradient problem.objective x) d +
                dotProduct lamStar (problem.constraintVector x) := by
          -- Route correction: rewrite the fixed-`λ*` stationary pairing through the same
          -- stage-feasibility equation instead of searching for a vanished trial-pairing term.
          calc
            inner ℝ (gradient problem.objective x - problem.constraintGradientCombination x lamStar) d =
                inner ℝ (gradient problem.objective x) d -
                  inner ℝ (problem.constraintGradientCombination x lamStar) d := by
                    rw [inner_sub_left]
            _ =
                inner ℝ (gradient problem.objective x) d -
                  dotProduct lamStar
                    (Matrix.toEuclideanLin ((problem.constraintGradientMatrix x).transpose) d) := by
                      rw [← hPairingStar]
            _ =
                inner ℝ (gradient problem.objective x) d +
                  dotProduct lamStar (problem.constraintVector x) := by
                      rw [hStageFeasible]
                      simp [dotProduct_neg]
        have hMultiplierErrorExpand :
            dotProduct
                (lambdaTrial - lamStar)
                (problem.constraintVector (x + d) - (1 / 2 : ℝ) • problem.constraintVector x) =
              (dotProduct lambdaTrial (problem.constraintVector (x + d)) -
                  (1 / 2 : ℝ) * dotProduct lambdaTrial (problem.constraintVector x)) -
                (dotProduct lamStar (problem.constraintVector (x + d)) -
                  (1 / 2 : ℝ) * dotProduct lamStar (problem.constraintVector x)) := by
          -- Expand the explicit multiplier-error pairing once before the final scalar cleanup.
          change
              (lambdaTrial.ofLp - lamStar.ofLp) ⬝ᵥ
                  ((problem.constraintVector (x + d)).ofLp - (1 / 2 : ℝ) • (problem.constraintVector x).ofLp) =
                (lambdaTrial.ofLp ⬝ᵥ (problem.constraintVector (x + d)).ofLp -
                    (1 / 2 : ℝ) * (lambdaTrial.ofLp ⬝ᵥ (problem.constraintVector x).ofLp)) -
                  (lamStar.ofLp ⬝ᵥ (problem.constraintVector (x + d)).ofLp -
                    (1 / 2 : ℝ) * (lamStar.ofLp ⬝ᵥ (problem.constraintVector x).ofLp))
          rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_smul, dotProduct_smul]
          ring
        rw [hTrialStageTerm, hStationaryStageTerm]
        rw [EqualityConstrainedProblem.lagrangian_eq, EqualityConstrainedProblem.lagrangian_eq]
        rw [hMultiplierErrorExpand]
        simp [dotProduct, EqualityConstrainedProblem.constraintVector, sub_eq_add_neg, mul_add,
          mul_comm]
        ring

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the method-owned SQP Jacobian agrees with the
canonical constraint-gradient matrix as a continuous linear map. -/
private lemma constraintJacobian_eq_constraintGradientMatrix
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (x : Point n) :
    method.constraintJacobian x =
      (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)).toContinuousLinearMap := by
  ext lam i
  -- Compare the two Jacobian owners on one multiplier and one coordinate.
  calc
    (method.constraintJacobian x lam) i = (problem.constraintGradientCombination x lam) i := by
      exact congrArg (fun v : Point n ↦ v i) (congrFun (hConstraintJacobian x) lam)
    _ = (Matrix.toEuclideanLin (problem.constraintGradientMatrix x) lam) i := by
        exact
          congrArg
            (fun v : Point n ↦ v i)
            (constraintGradientMatrixAction_eq_constraintGradientCombination
              problem x lam).symm

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: `method.stageFeasible k d` matches the canonical
matrix-feasible set at the stage iterate `method.iterate k`. -/
private lemma stageFeasible_iff_matrixFeasible
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethod n m)
    (hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x)
    (k : ℕ)
    (d : Point n) :
    method.stageFeasible k d ↔
      d ∈ equalitySmoothExactPenaltyFeasibleSet
        problem.constraintGradientMatrix
        (fun _ : Point n ↦ method.constraintValue k)
        (method.iterate k) := by
  let A := problem.constraintGradientMatrix (method.iterate k)
  have hJacobian :
      method.constraintJacobian (method.iterate k) =
        (Matrix.toEuclideanLin A).toContinuousLinearMap :=
    constraintJacobian_eq_constraintGradientMatrix
      problem method hConstraintJacobian (method.iterate k)
  have hAdjoint :
      Matrix.toEuclideanLin A.transpose = (Matrix.toEuclideanLin A).adjoint := by
    simpa using (Matrix.toEuclideanLin_conjTranspose_eq_adjoint A)
  -- Normalize both feasibility predicates to the same affine matrix equation.
  rw [SmoothExactPenaltyMethod.stageFeasible_iff, mem_equalitySmoothExactPenaltyFeasibleSet_iff]
  rw [hJacobian, ← LinearMap.adjoint_toContinuousLinearMap (Matrix.toEuclideanLin A)]
  rw [← hAdjoint]
  simp [A, eq_neg_iff_add_eq_zero]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the recorded search direction is stage-feasible at
every positive stage because it solves the recorded SQP subproblem. -/
private lemma searchDirection_stageFeasible
    (method : SmoothExactPenaltyMethod n m)
    {k : ℕ}
    (hk : 1 ≤ k) :
    method.stageFeasible k (method.searchDirection k) := by
  -- Feasibility is the first component of the recorded search-direction optimality owner.
  change (method.searchDirection k).ofLp ∈ method.sqpSubproblem k
  exact
    (WilsonHanPowellSubproblem.isSearchDirection_iff_mem_and_forall
      (method.sqpSubproblem k)
      (method.searchDirection k).ofLp).1
      (method.direction_solution_at hk) |>.1

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: if a normed sequence does not converge to `0`, then some
positive lower norm bound occurs frequently along the tail. -/
private lemma frequentlyNormGe_of_not_tendsto_zero
    {α : Type*} [SeminormedAddCommGroup α]
    (u : ℕ → α)
    (hNot : ¬ Tendsto u atTop (nhds (0 : α))) :
    ∃ η > 0, ∃ᶠ k in atTop, η ≤ ‖u k‖ := by
  -- Failure of metric convergence to `0` yields a fixed radius that the tail misses
  -- infinitely often.
  rw [Metric.tendsto_nhds] at hNot
  push Not at hNot
  rcases hNot with ⟨η, hη, hFreq⟩
  refine ⟨η, hη, ?_⟩
  exact hFreq.mono fun k hk ↦ by
    simpa [dist_eq_norm] using hk

omit problem method κ hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the fixed-`initialSigma` equality-penalty comparison
construction at one active stage produces a stage-feasible comparison direction together with
its exact stationarity equation. -/
private lemma comparisonDirectionSpecAtStageInitialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ y : Point n, ∃ π : LagrangeNewtonMultiplier m,
      method.stageFeasible k y ∧
        IsMinOn
          (fun d : Point n ↦
            equalitySmoothExactPenaltySubproblemObjective
              (fun _ : Point n ↦ gradient problem.objective (method.iterate k))
              method.initialSigma
              (method.iterate k)
              d)
          {d : Point n | method.stageFeasible k d}
          y ∧
        gradient problem.objective (method.iterate k) + method.initialSigma • y =
          method.constraintJacobian (method.iterate k) π := by
  rcases method.isFor with
    ⟨pseudoinverseField, hPseudoInv, _hSubproblemObjective, hConstraintValue, _hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  have hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    funext lam
    exact hConstraintJacobianRaw x lam
  let x := method.iterate k
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let c : Point n → LagrangeNewtonMultiplier m := fun _ : Point n ↦ method.constraintValue k
  let g : Point n → Point n := fun _ : Point n ↦ gradient problem.objective x
  have hd0 :
      method.searchDirection k ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- Use stage feasibility of the recorded search direction as the nonempty feasible witness.
    simpa [x, c] using
      (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
        hConstraintJacobian k (method.searchDirection k)).1
        (searchDirection_stageFeasible method.toSmoothExactPenaltyMethod hk)
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The chosen pseudoinverse field is attached to the same Jacobian matrix owner.
    simpa [isChosenPseudoInverseAt, A,
      problemConstraintJacobian_eq_constraintGradientMatrix problem x] using hPseudoInv x
  let π :=
    equalitySmoothExactPenaltyMultiplier g c pseudoinverseField method.initialSigma x
  let y : Point n :=
    method.initialSigma⁻¹ • (Matrix.toEuclideanLin (A x) π - g x)
  have hrowProjector :
      Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) = c x :=
    rowProjector_apply_constraint_eq A pseudoinverseField c x hAplus hd0
  have hAπ :
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π) =
        Matrix.toEuclideanLin ((A x).transpose) (g x) - method.initialSigma • c x := by
    -- Collapse the pseudoinverse multiplier formula to the affine constraint residual.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π)
          = Matrix.toEuclideanLin ((A x).transpose * A x) π := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (((A x).transpose * A x) * pseudoinverseField x)
            (g x - method.initialSigma •
              Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp [π, equalitySmoothExactPenaltyMultiplier_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose)
            (g x - method.initialSigma •
              Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            method.initialSigma •
              Matrix.toEuclideanLin ((A x).transpose)
                (Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            method.initialSigma •
              Matrix.toEuclideanLin (((A x).transpose) * (pseudoinverseField x).transpose) (c x) := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            method.initialSigma •
              Matrix.toEuclideanLin ((pseudoinverseField x * A x).transpose) (c x) := by
              simp [Matrix.transpose_mul]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) -
            method.initialSigma • Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) := by
              rw [hAplus.2.2.2]
      _ = Matrix.toEuclideanLin ((A x).transpose) (g x) - method.initialSigma • c x := by
              rw [hrowProjector]
  have hyFeasible :
      y ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- The comparison direction satisfies the affine linearized constraints exactly.
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff]
    calc
      Matrix.toEuclideanLin ((A x).transpose) y + c x
          = method.initialSigma⁻¹ •
              (Matrix.toEuclideanLin ((A x).transpose)
                (Matrix.toEuclideanLin (A x) π) -
                Matrix.toEuclideanLin ((A x).transpose) (g x)) +
              c x := by
                simp [y, LinearMap.map_sub]
      _ = method.initialSigma⁻¹ • (-method.initialSigma • c x) + c x := by
            rw [hAπ]
            simp
      _ = 0 := by
            simp [smul_smul, method.initialSigma_pos.ne']
  have hStationary :
      g x + method.initialSigma • y = Matrix.toEuclideanLin (A x) π := by
    -- The same pseudoinverse formula also solves the quadratic stationarity equation.
    calc
      g x + method.initialSigma • y
          = g x +
              method.initialSigma •
                (method.initialSigma⁻¹ • (Matrix.toEuclideanLin (A x) π - g x)) := by
              rfl
      _ = g x + (Matrix.toEuclideanLin (A x) π - g x) := by
            simp [smul_smul, method.initialSigma_pos.ne']
      _ = Matrix.toEuclideanLin (A x) π := by
            simp
  have hMinMatrix :
      IsMinOn
        (equalitySmoothExactPenaltySubproblemObjective g method.initialSigma x)
        (equalitySmoothExactPenaltyFeasibleSet A c x)
        y :=
    isMinOn_of_equalitySubproblemStationary A g c method.initialSigma x π y
      method.initialSigma_pos hyFeasible hStationary
  refine ⟨y, π, ?_, ?_, ?_⟩
  · -- Transport the Chapter 10 feasible direction back to the stage-feasible owner.
    simpa [x, c] using
      (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
        hConstraintJacobian k y).2 hyFeasible
  · rw [isMinOn_iff]
    intro z hz
    have hzMatrix :
        z ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
      simpa [x, c] using
        (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
          hConstraintJacobian k z).1 hz
    -- Transport the minimizing property back to the stage-feasible owner.
    rw [isMinOn_iff] at hMinMatrix
    simpa [g, x] using hMinMatrix z hzMatrix
  · -- Rewrite the Chapter 10 stationarity identity through the stage Jacobian owner.
    simpa [g, x, A,
      constraintJacobian_eq_constraintGradientMatrix
        problem
        method.toSmoothExactPenaltyMethod
        hConstraintJacobian
        x] using hStationary

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the fixed-`initialSigma` minimum-norm equality-feasible
comparison direction is the canonical `g = 0` comparison object used for the curvature branch. -/
private lemma minimumNormStageFeasibleDirectionSpecAtInitialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {k : ℕ}
    (hk : 1 ≤ k) :
    ∃ y : Point n, ∃ π : LagrangeNewtonMultiplier m,
      method.stageFeasible k y ∧
        IsMinOn
          (fun d : Point n ↦ (method.initialSigma / 2) * ‖d‖ ^ (2 : ℕ))
          {d : Point n | method.stageFeasible k d}
          y ∧
        method.constraintJacobian (method.iterate k) π = method.initialSigma • y := by
  rcases method.isFor with
    ⟨pseudoinverseField, hPseudoInv, _hSubproblemObjective, hConstraintValue, _hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  have hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    funext lam
    exact hConstraintJacobianRaw x lam
  let x := method.iterate k
  let A : Point n → Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix
  let c : Point n → LagrangeNewtonMultiplier m := fun _ : Point n ↦ method.constraintValue k
  have hd0 :
      method.searchDirection k ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- The recorded search direction witnesses nonemptiness of the linearized feasible set.
    simpa [c, x] using
      (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
        hConstraintJacobian k (method.searchDirection k)).1
        (searchDirection_stageFeasible method.toSmoothExactPenaltyMethod hk)
  have hAplus :
      isChosenPseudoInverseAt A pseudoinverseField x := by
    -- The fixed pseudoinverse field in `method.isFor` is attached to the same Jacobian owner.
    simpa [isChosenPseudoInverseAt, A,
      problemConstraintJacobian_eq_constraintGradientMatrix problem x] using hPseudoInv x
  let π :=
    equalitySmoothExactPenaltyMultiplier
      (fun _ : Point n ↦ 0)
      c
      pseudoinverseField
      method.initialSigma
      x
  let y : Point n := method.initialSigma⁻¹ • Matrix.toEuclideanLin (A x) π
  have hrowProjector :
      Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) = c x :=
    rowProjector_apply_constraint_eq A pseudoinverseField c x hAplus hd0
  have hAπ :
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π) =
        -method.initialSigma • c x := by
    -- Specialize the equality-penalty multiplier formula to the minimum-norm branch `g = 0`.
    calc
      Matrix.toEuclideanLin ((A x).transpose) (Matrix.toEuclideanLin (A x) π)
          = Matrix.toEuclideanLin ((A x).transpose * A x) π := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (((A x).transpose * A x) * pseudoinverseField x)
            (-method.initialSigma •
              Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp [π, equalitySmoothExactPenaltyMultiplier_apply]
      _ = Matrix.toEuclideanLin ((A x).transpose)
            (-method.initialSigma •
              Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              rw [transpose_mul_mul_pseudoInverse_eq A pseudoinverseField x hAplus]
      _ = -method.initialSigma •
            Matrix.toEuclideanLin ((A x).transpose)
              (Matrix.toEuclideanLin ((pseudoinverseField x).transpose) (c x)) := by
              simp
      _ = -method.initialSigma •
            Matrix.toEuclideanLin (((A x).transpose) * (pseudoinverseField x).transpose) (c x) := by
              rw [toEuclideanLin_mul_apply]
      _ = -method.initialSigma •
            Matrix.toEuclideanLin ((pseudoinverseField x * A x).transpose) (c x) := by
              simp [Matrix.transpose_mul]
      _ = -method.initialSigma • Matrix.toEuclideanLin (pseudoinverseField x * A x) (c x) := by
              rw [hAplus.2.2.2]
      _ = -method.initialSigma • c x := by
              rw [hrowProjector]
  have hyFeasible :
      y ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
    -- The pseudoinverse minimum-norm candidate satisfies the linearized equality exactly.
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff]
    calc
      Matrix.toEuclideanLin ((A x).transpose) y + c x
          = method.initialSigma⁻¹ •
              Matrix.toEuclideanLin ((A x).transpose)
                (Matrix.toEuclideanLin (A x) π) +
              c x := by
                simp [y]
      _ = method.initialSigma⁻¹ • (-method.initialSigma • c x) + c x := by
            rw [hAπ]
      _ = 0 := by
            simp [smul_smul, method.initialSigma_pos.ne']
  have hStationary :
      (fun _ : Point n ↦ 0) x + method.initialSigma • y = Matrix.toEuclideanLin (A x) π := by
    -- The same candidate satisfies the quadratic stationarity equation at penalty
    -- `initialSigma`.
    calc
      (fun _ : Point n ↦ 0) x + method.initialSigma • y
          = 0 + method.initialSigma •
              (method.initialSigma⁻¹ • Matrix.toEuclideanLin (A x) π) := by
                rfl
      _ = Matrix.toEuclideanLin (A x) π := by
            simp [smul_smul, method.initialSigma_pos.ne']
  have hMinMatrix :
      IsMinOn
        (equalitySmoothExactPenaltySubproblemObjective (fun _ : Point n ↦ 0) method.initialSigma x)
        (equalitySmoothExactPenaltyFeasibleSet A c x)
        y :=
    isMinOn_of_equalitySubproblemStationary A (fun _ : Point n ↦ 0) c method.initialSigma x π y
      method.initialSigma_pos hyFeasible hStationary
  refine ⟨y, π, ?_, ?_, ?_⟩
  · -- Transport the matrix-feasible witness back to the stage-feasible owner.
    simpa [c, x] using
      (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
        hConstraintJacobian k y).2 hyFeasible
  · rw [isMinOn_iff]
    intro z hz
    have hzMatrix :
        z ∈ equalitySmoothExactPenaltyFeasibleSet A c x := by
      simpa [c, x] using
        (stageFeasible_iff_matrixFeasible problem method.toSmoothExactPenaltyMethod
          hConstraintJacobian k z).1 hz
    -- The minimum-norm statement is first proved in the canonical matrix-feasible owner.
    simpa [equalitySmoothExactPenaltySubproblemObjective_apply] using hMinMatrix hzMatrix
  · -- Rewrite the multiplier image through the method-owned Jacobian once.
    calc
      method.constraintJacobian (method.iterate k) π
          = Matrix.toEuclideanLin (A x) π := by
              simp [x, A,
                constraintJacobian_eq_constraintGradientMatrix
                  problem
                  method.toSmoothExactPenaltyMethod
                  hConstraintJacobian
                  x]
      _ = method.initialSigma • y := by
              simp [y, smul_smul, method.initialSigma_pos.ne']

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: two feasible stage directions differ by a nullspace
vector of the stage Jacobian. -/
private lemma stageFeasible_sub_difference_in_nullspace
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) {d d' : Point n}
    (hd : method.stageFeasible k d) (hd' : method.stageFeasible k d') :
    (method.constraintJacobian (method.iterate k)).adjoint (d' - d) = 0 := by
  have hdEq := (SmoothExactPenaltyMethod.stageFeasible_iff method k d).1 hd
  have hd'Eq := (SmoothExactPenaltyMethod.stageFeasible_iff method k d').1 hd'
  -- Subtract the two linearized feasibility equations to move into the Jacobian nullspace.
  calc
    (method.constraintJacobian (method.iterate k)).adjoint (d' - d)
        = (method.constraintJacobian (method.iterate k)).adjoint d' -
            (method.constraintJacobian (method.iterate k)).adjoint d := by
            simp
    _ = -method.constraintValue k - (-method.constraintValue k) := by rw [hd'Eq, hdEq]
    _ = 0 := by simp

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: moving a feasible direction along a nullspace vector of
the stage Jacobian preserves stage feasibility. -/
private lemma stageFeasible_add_smul_of_nullspace
    (method : SmoothExactPenaltyMethod n m) (k : ℕ) {y z : Point n}
    (hy : method.stageFeasible k y)
    (hz : (method.constraintJacobian (method.iterate k)).adjoint z = 0)
    (t : ℝ) :
    method.stageFeasible k (y + t • z) := by
  -- The affine feasibility equation is stable under translations by homogeneous nullspace
  -- directions of the current Jacobian.
  rw [SmoothExactPenaltyMethod.stageFeasible_iff] at hy ⊢
  calc
    (method.constraintJacobian (method.iterate k)).adjoint (y + t • z)
        = (method.constraintJacobian (method.iterate k)).adjoint y +
            t • (method.constraintJacobian (method.iterate k)).adjoint z := by
              simp
    _ = -method.constraintValue k := by simp [hy, hz]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: a minimum-norm stage-feasible comparison direction is
orthogonal to the nullspace gap from any other feasible direction, so the squared norms split
Pythagoreanly. -/
private lemma minimumNormFeasible_orthogonalGap
    (method : SmoothExactPenaltyMethod n m)
    {σbar : ℝ} (hσbar : 0 < σbar)
    {k : ℕ} {y d : Point n}
    (hy : method.stageFeasible k y)
    (hMinOn :
      IsMinOn
        (fun z : Point n ↦ (σbar / 2) * ‖z‖ ^ (2 : ℕ))
        {z : Point n | method.stageFeasible k z}
        y)
    (hd : method.stageFeasible k d) :
    inner ℝ y (d - y) = 0 ∧
      (method.constraintJacobian (method.iterate k)).adjoint (d - y) = 0 ∧
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ) := by
  let z : Point n := d - y
  have hzNull :
      (method.constraintJacobian (method.iterate k)).adjoint z = 0 := by
    simpa [z] using stageFeasible_sub_difference_in_nullspace method k hy hd
  have hLineMin :
      ∀ t : ℝ,
        (σbar / 2) * ‖y‖ ^ (2 : ℕ) ≤
          (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) := by
    intro t
    -- Every perturbation of `y` by the nullspace gap stays feasible, so minimality at `y`
    -- controls the whole affine feasible line.
    exact hMinOn (stageFeasible_add_smul_of_nullspace method k hy hzNull t)
  have hInnerZero : inner ℝ y z = 0 := by
    by_cases hzZero : z = 0
    · simp [hzZero]
    · have hzNormSqPos : 0 < ‖z‖ ^ (2 : ℕ) := by
        have hzNormPos : 0 < ‖z‖ := norm_pos_iff.mpr hzZero
        nlinarith
      let t : ℝ := -(inner ℝ y z) / ‖z‖ ^ (2 : ℕ)
      have hMinT := hLineMin t
      have hGap :
          0 ≤
            t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ) := by
        have hScaled :
            0 ≤
              (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ) := by
          linarith
        have hRewrite :
            (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ) =
              σbar * (t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
          calc
            (σbar / 2) * ‖y + t • z‖ ^ (2 : ℕ) -
                (σbar / 2) * ‖y‖ ^ (2 : ℕ)
                = (σbar / 2) *
                    (2 * inner ℝ y (t • z) + ‖t • z‖ ^ (2 : ℕ)) := by
                      rw [norm_add_sq_real y (t • z)]
                      ring
            _ = σbar * (inner ℝ y (t • z) + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
                  ring
            _ = σbar * (t * inner ℝ y z + (1 / 2 : ℝ) * ‖t • z‖ ^ (2 : ℕ)) := by
                  simp [real_inner_smul_right]
        rw [hRewrite] at hScaled
        nlinarith [hScaled, hσbar]
      have hNormSmul :
          ‖t • z‖ ^ (2 : ℕ) = t ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
        calc
          ‖t • z‖ ^ (2 : ℕ) = (|t| * ‖z‖) ^ (2 : ℕ) := by simp [norm_smul, Real.norm_eq_abs]
          _ = t ^ (2 : ℕ) * ‖z‖ ^ (2 : ℕ) := by
                rw [pow_two, pow_two]
                calc
                  |t| * ‖z‖ * (|t| * ‖z‖) = |t| * |t| * (‖z‖ * ‖z‖) := by ring
                  _ = t * t * (‖z‖ * ‖z‖) := by
                        have habs : |t| * |t| = t * t := by
                          nlinarith [sq_abs t]
                        rw [habs]
                  _ = t * t * ‖z‖ ^ (2 : ℕ) := by rw [pow_two]
      have hPoly :
          0 ≤ t * inner ℝ y z + (1 / 2 : ℝ) * (t ^ (2 : ℕ)) * ‖z‖ ^ (2 : ℕ) := by
        rw [hNormSmul] at hGap
        simpa [mul_assoc, mul_left_comm, mul_comm] using hGap
      have hValue :
          t * inner ℝ y z + (1 / 2 : ℝ) * (t ^ (2 : ℕ)) * ‖z‖ ^ (2 : ℕ) =
            -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) := by
        dsimp [t]
        field_simp [hzNormSqPos.ne']
        ring_nf
      rw [hValue] at hPoly
      have hNonpos :
          -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) ≤ 0 := by
        have hNumNonpos : -((inner ℝ y z) ^ (2 : ℕ)) ≤ 0 := by
          nlinarith [sq_nonneg (inner ℝ y z)]
        have hDenNonneg : 0 ≤ 2 * ‖z‖ ^ (2 : ℕ) := by positivity
        exact div_nonpos_of_nonpos_of_nonneg hNumNonpos hDenNonneg
      have hZeroFrac :
          -((inner ℝ y z) ^ (2 : ℕ)) / (2 * ‖z‖ ^ (2 : ℕ)) = 0 := by
        exact le_antisymm hNonpos hPoly
      have hInnerSqZero : (inner ℝ y z) ^ (2 : ℕ) = 0 := by
        field_simp [hzNormSqPos.ne'] at hZeroFrac
        nlinarith [hZeroFrac]
      exact sq_eq_zero_iff.mp hInnerSqZero
  have hPythagorean :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖z‖ ^ (2 : ℕ) := by
    -- After orthogonality, the feasible component and nullspace gap split the norm exactly.
    calc
      ‖d‖ ^ (2 : ℕ) = ‖y + z‖ ^ (2 : ℕ) := by simp [z]
      _ = ‖y‖ ^ (2 : ℕ) + 2 * inner ℝ y z + ‖z‖ ^ (2 : ℕ) := by
            simpa using norm_add_sq_real y z
      _ = ‖y‖ ^ (2 : ℕ) + ‖z‖ ^ (2 : ℕ) := by rw [hInnerZero]; ring
  exact ⟨by simpa [z] using hInnerZero, by simpa [z] using hzNull, by simpa [z] using hPythagorean⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: a Pythagorean norm split keeps the nullspace-gap
component bounded by the original direction norm. -/
private lemma pythagoreanGapNorm_le
    {d y : Point n}
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    ‖d - y‖ ≤ ‖d‖ := by
  -- The gap norm is one summand in the total squared norm.
  nlinarith [sq_nonneg ‖y‖, norm_nonneg (d - y), norm_nonneg d, hPythag]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the same Pythagorean split also bounds the comparison
direction norm by the original direction norm. -/
private lemma pythagoreanComparisonNorm_le
    {d y : Point n}
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    ‖y‖ ≤ ‖d‖ := by
  -- The comparison direction is the other summand in the squared norm split.
  nlinarith [sq_nonneg ‖d - y‖, norm_nonneg y, norm_nonneg d, hPythag]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: if the comparison direction is at most half of the
ambient search direction, then the Pythagorean nullspace gap keeps at least half of the ambient
norm. -/
private lemma pythagoreanGapNorm_half_of_comparison_le_half
    {d y : Point n}
    (hyHalf : ‖y‖ ≤ ‖d‖ / 2)
    (hPythag :
      ‖d‖ ^ (2 : ℕ) = ‖y‖ ^ (2 : ℕ) + ‖d - y‖ ^ (2 : ℕ)) :
    ‖d‖ / 2 ≤ ‖d - y‖ := by
  by_cases hdNonpos : ‖d‖ ≤ 0
  · have hHalfNonpos : ‖d‖ / 2 ≤ 0 := by nlinarith
    exact le_trans hHalfNonpos (norm_nonneg _)
  · have hdPos : 0 < ‖d‖ := lt_of_not_ge hdNonpos
    by_contra hGapSmall
    have hGapLt : ‖d - y‖ < ‖d‖ / 2 := lt_of_not_ge hGapSmall
    have hNormSqUpper : ‖d‖ ^ (2 : ℕ) < ‖d‖ ^ (2 : ℕ) := by
      nlinarith [hyHalf, hGapLt, hdPos, norm_nonneg y, norm_nonneg (d - y), hPythag]
    exact (lt_irrefl (‖d‖ ^ (2 : ℕ))) hNormSqUpper

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: nullspace curvature plus a sufficiently small
comparison direction yields a quadratic lower bound for the full Hessian term. -/
private lemma quadraticLowerBound_of_nullspaceGap
    {B : Point n →L[ℝ] Point n} {δ M η D : ℝ} {d y : Point n}
    (hδ_pos : 0 < δ)
    (hη_pos : 0 < η)
    (hCurv :
      δ * ‖d - y‖ ^ (2 : ℕ) ≤ inner ℝ (d - y) (B (d - y)))
    (hOpNorm : ‖B‖ ≤ M)
    (hNormUpper : ‖d‖ ≤ D)
    (hGapUpper : ‖d - y‖ ≤ D)
    (hGapLower : η / 2 ≤ ‖d - y‖)
    (hErrorSmall : 2 * M * D * ‖y‖ ≤ δ * η ^ (2 : ℕ) / 8) :
    δ * η ^ (2 : ℕ) / 8 ≤ inner ℝ d (B d) := by
  let z : Point n := d - y
  have hM_nonneg : 0 ≤ M := le_trans (norm_nonneg B) hOpNorm
  have hSplit : d = z + y := by
    dsimp [z]
    rw [sub_add_cancel]
  have hExpand :
      inner ℝ d (B d) =
        inner ℝ z (B z) + inner ℝ z (B y) + inner ℝ y (B d) := by
    -- Rewrite the full quadratic term through the nullspace gap and the comparison direction.
    calc
      inner ℝ d (B d) = inner ℝ (z + y) (B d) := by rw [hSplit]
      _ = inner ℝ z (B d) + inner ℝ y (B d) := by rw [inner_add_left]
      _ = inner ℝ z (B z + B y) + inner ℝ y (B d) := by rw [hSplit, map_add]
      _ = inner ℝ z (B z) + inner ℝ z (B y) + inner ℝ y (B d) := by
            rw [inner_add_right]
  have hCross1Abs : |inner ℝ z (B y)| ≤ M * D * ‖y‖ := by
    calc
      |inner ℝ z (B y)| ≤ ‖z‖ * ‖B y‖ := by
        simpa using abs_real_inner_le_norm z (B y)
      _ ≤ ‖z‖ * (‖B‖ * ‖y‖) := by
            gcongr
            exact B.le_opNorm y
      _ ≤ ‖z‖ * (M * ‖y‖) := by
            gcongr
      _ = M * ‖z‖ * ‖y‖ := by ring
      _ ≤ M * D * ‖y‖ := by
            gcongr
  have hCross2Abs : |inner ℝ y (B d)| ≤ M * D * ‖y‖ := by
    calc
      |inner ℝ y (B d)| ≤ ‖y‖ * ‖B d‖ := by
        simpa using abs_real_inner_le_norm y (B d)
      _ ≤ ‖y‖ * (‖B‖ * ‖d‖) := by
            gcongr
            exact B.le_opNorm d
      _ ≤ ‖y‖ * (M * ‖d‖) := by
            gcongr
      _ = M * ‖d‖ * ‖y‖ := by ring
      _ ≤ M * D * ‖y‖ := by
            gcongr
  have hCross1Lower : -(M * D * ‖y‖) ≤ inner ℝ z (B y) := by
    exact neg_le_of_abs_le hCross1Abs
  have hCross2Lower : -(M * D * ‖y‖) ≤ inner ℝ y (B d) := by
    exact neg_le_of_abs_le hCross2Abs
  have hCurvHalf : δ * η ^ (2 : ℕ) / 4 ≤ inner ℝ z (B z) := by
    -- The nullspace gap carries at least half of the target norm scale.
    have hGapSq : (η / 2) ^ (2 : ℕ) ≤ ‖z‖ ^ (2 : ℕ) := by
      nlinarith [hGapLower, norm_nonneg z, hη_pos]
    nlinarith [hCurv, hGapSq, hδ_pos]
  -- The smallness of the comparison direction absorbs both cross terms.
  calc
    δ * η ^ (2 : ℕ) / 8
        ≤ inner ℝ z (B z) - 2 * M * D * ‖y‖ := by
            nlinarith [hCurvHalf, hErrorSmall]
    _ ≤ inner ℝ d (B d) := by
          rw [hExpand]
          nlinarith [hCross1Lower, hCross2Lower]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: along any positive active tail, the fixed-`initialSigma`
minimum-norm feasible directions are controlled by the constraint residual, and the gap from the
actual search direction lies in the Jacobian nullspace with a Pythagorean norm split. -/
private lemma eventually_minNormStageFeasibleTailAtInitialSigma
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {κ : ℕ → ℕ} {xBar : Point n}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xBar)) :
    ∃ γ : ℝ, 0 < γ ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        ∃ y : Point n,
          method.stageFeasible (κ t) y ∧
            IsMinOn
              (fun d : Point n ↦ (method.initialSigma / 2) * ‖d‖ ^ (2 : ℕ))
              {d : Point n | method.stageFeasible (κ t) d}
              y ∧
            γ * ‖y‖ ≤ ‖problem.constraintVector (method.iterate (κ t))‖ ∧
            (method.constraintJacobian (method.iterate (κ t))).adjoint
                (method.searchDirection (κ t) - y) = 0 ∧
            ‖method.searchDirection (κ t)‖ ^ (2 : ℕ) =
              ‖y‖ ^ (2 : ℕ) + ‖method.searchDirection (κ t) - y‖ ^ (2 : ℕ) := by
  -- Extract the Jacobian lower bound once, then package the minimum-norm feasible comparison
  -- direction together with its nullspace gap and Pythagorean decomposition.
  rcases
      eventuallyConstraintJacobianLowerBound_of_iterateTail
        problem
        method
        hConstraintC1
        hA_fullColumnRank
        hIterateTendsto with
    ⟨γ, hγ_pos, K, hγTail⟩
  refine ⟨γ, hγ_pos, K, ?_⟩
  intro t ht
  rcases method.isFor with
    ⟨_pseudoinverseField, _hPseudoInv, _hSubproblemObjective, hConstraintValue, _hPhi,
      _hSigmaBridge, _hConstraintJacobianRaw⟩
  rcases
      minimumNormStageFeasibleDirectionSpecAtInitialSigma
        problem
        method
        (hκPos t) with
    ⟨y, π, hy, hMinOn, hRangeEq⟩
  have hRange :
      method.initialSigma • y ∈ (method.constraintJacobian (method.iterate (κ t))).range := by
    exact ⟨π, hRangeEq⟩
  have hRangeLower :
      γ * ‖method.initialSigma • y‖ ≤
        ‖(method.constraintJacobian (method.iterate (κ t))).adjoint (method.initialSigma • y)‖ :=
    adjoint_lower_bound_on_range_of_antilipschitz_map
      (method.constraintJacobian (method.iterate (κ t)))
      hγ_pos
      (hγTail ht)
      hRange
  have hyEq :
      (method.constraintJacobian (method.iterate (κ t))).adjoint y =
        -problem.constraintVector (method.iterate (κ t)) := by
    -- Normalize stage feasibility to the affine equality constraint surface.
    simpa [hConstraintValue (κ t)] using
      (SmoothExactPenaltyMethod.stageFeasible_iff method.toSmoothExactPenaltyMethod (κ t) y).1 hy
  have hResidualScaled :
      γ * (method.initialSigma * ‖y‖) ≤
        method.initialSigma * ‖problem.constraintVector (method.iterate (κ t))‖ := by
    -- Apply the Jacobian lower bound to the minimum-norm range witness.
    simpa [hyEq, norm_smul, Real.norm_of_nonneg method.initialSigma_pos.le,
      mul_assoc, mul_left_comm, mul_comm] using hRangeLower
  have hResidual :
      γ * ‖y‖ ≤ ‖problem.constraintVector (method.iterate (κ t))‖ := by
    nlinarith [hResidualScaled, method.initialSigma_pos]
  have hSearchFeasible :
      method.stageFeasible (κ t) (method.searchDirection (κ t)) :=
    searchDirection_stageFeasible method.toSmoothExactPenaltyMethod (hκPos t)
  rcases
      minimumNormFeasible_orthogonalGap
        method.toSmoothExactPenaltyMethod
        method.initialSigma_pos
        hy
        hMinOn
        hSearchFeasible with
    ⟨_hOrth, hGapNull, hGapPythag⟩
  exact ⟨y, hy, hMinOn, hResidual, hGapNull, hGapPythag⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on a completely active run, the actual Hessian operators
inherit one global operator-norm bound from the source-facing boundedness hypothesis. -/
private lemma actualHessianNormBound_of_noTermination
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j) :
    ∃ M : ℝ, 0 < M ∧ ∀ k : ℕ, ‖method.hessianOperator k‖ ≤ M := by
  have hActualBounded : Bornology.IsBounded (Set.range method.hessianOperator) := by
    refine hB_bounded.subset ?_
    intro B hB
    rcases hB with ⟨k, rfl⟩
    have hNoUpToK : ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ k ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    -- Before termination, the source-facing Hessian owner agrees with the actual operator.
    exact
      ⟨k,
        SmoothExactPenaltyMethod.sourceHessianOperator_eq_hessianOperator_of_no_terminatedAt
          method.toSmoothExactPenaltyMethod
          hNoUpToK⟩
  rcases (Metric.isBounded_iff_subset_closedBall (0 : Point n →L[ℝ] Point n)).1 hActualBounded with
    ⟨R, hR⟩
  let M : ℝ := max R 0 + 1
  have hM_pos : 0 < M := by
    dsimp [M]
    positivity
  refine ⟨M, hM_pos, ?_⟩
  intro k
  have hk : method.hessianOperator k ∈ Metric.closedBall 0 R := hR ⟨k, rfl⟩
  rw [Metric.mem_closedBall, dist_eq_norm, sub_zero] at hk
  have hR_le_M : R ≤ M := by
    dsimp [M]
    calc
      R ≤ max R 0 := le_max_left _ _
      _ ≤ max R 0 + 1 := by linarith
  exact le_trans hk hR_le_M

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the fixed-`initialSigma` Stage-3 derivative at inner
index `0` is eventually bounded above by `-ν ‖d_k‖²` along the active trial tail. This is the
Lean form of the source inequality `(12.7.18)` specialized to the full-step branch. -/
private lemma eventually_initialSlopeBudget_of_trialTail
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδ : 0 < δ)
    (hB_bounded : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (hNullspaceCurvatureActual :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d))
    {κ : ℕ → ℕ} {xStar : Point n}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hIterateTendsto :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xStar)) :
    ∃ ν : ℝ, 0 < ν ∧
      ∀ᶠ t : ℕ in atTop,
        method.phiDerivAtZero (κ t) 0 ≤
          -ν * ‖method.searchDirection (κ t)‖ ^ (2 : ℕ) := by
  -- Compare the search direction to the minimum-norm feasible comparison direction; either the
  -- nullspace gap is large enough to force curvature, or the constraint residual is large enough
  -- to force the penalty term.
  rcases
      eventually_minNormStageFeasibleTailAtInitialSigma
        problem
        method
        hConstraintC1
        hA_fullColumnRank
        hκPos
        hIterateTendsto with
    ⟨γ, hγ_pos, Kγ, hComparisonTail⟩
  rcases
      actualHessianNormBound_of_noTermination
        problem
        method
        hB_bounded
        hNoTermination with
    ⟨M, hM_pos, hHessianBound⟩
  let ε : ℝ := min (1 / 2 : ℝ) (δ / (16 * M))
  let νCurv : ℝ := δ / 16
  let νPenalty : ℝ := (1 / 4 : ℝ) * method.initialSigma * (γ * ε) ^ (2 : ℕ)
  let ν : ℝ := min νCurv νPenalty
  have hε_half : ε ≤ 1 / 2 := min_le_left _ _
  have hε_curv : ε ≤ δ / (16 * M) := min_le_right _ _
  have hε_pos : 0 < ε := by
    dsimp [ε]
    refine lt_min ?_ ?_
    · norm_num
    · positivity
  have hν_pos : 0 < ν := by
    dsimp [ν, νCurv, νPenalty]
    refine lt_min ?_ ?_
    · positivity
    · have hγε_sq_pos : 0 < (γ * ε) ^ (2 : ℕ) := by
        positivity
      nlinarith [method.initialSigma_pos, hγε_sq_pos]
  refine ⟨ν, hν_pos, Filter.eventually_atTop.2 ⟨Kγ, ?_⟩⟩
  intro t ht
  rcases hComparisonTail ht with ⟨y, hy, hMinOn, hResidual, hGapNull, hPythag⟩
  have hk : 1 ≤ κ t := hκPos t
  rcases
      zeroIndexSlopeConditionAtInitialSigma_of_noTermination
        problem
        method
        hNoTermination
        hk with
    ⟨hSlopeMain, hSlopeAux⟩
  let d : Point n := method.searchDirection (κ t)
  let stageGap : ℝ :=
    (1 / 2 : ℝ) *
      (inner ℝ d (method.hessianOperator (κ t) d) +
        method.initialSigma * ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ))
  have hSlopeMain' : method.phiDerivAtZero (κ t) 0 ≤ -stageGap := by
    simpa [stageGap, d] using hSlopeMain
  have hPenaltyLower :
      (1 / 4 : ℝ) * method.initialSigma *
          ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) ≤
        stageGap := by
    have hAux :
        -stageGap ≤
          -((1 / 4 : ℝ) * method.initialSigma *
            ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ)) := by
      simpa [stageGap, d] using hSlopeAux
    linarith
  by_cases hdZero : d = 0
  · have hNonpos :
        method.phiDerivAtZero (κ t) 0 ≤ 0 :=
      phiDerivAtZero_nonpos_of_noTermination problem method hNoTermination hk
    simpa [d, hdZero, ν] using hNonpos
  · have hdNormPos : 0 < ‖d‖ := norm_pos_iff.mpr hdZero
    have hComparisonNorm : ‖y‖ ≤ ‖d‖ := pythagoreanComparisonNorm_le hPythag
    by_cases hySmall : ‖y‖ ≤ ε * ‖d‖
    · have hyHalf : ‖y‖ ≤ ‖d‖ / 2 := by
        calc
          ‖y‖ ≤ ε * ‖d‖ := hySmall
          _ ≤ (1 / 2 : ℝ) * ‖d‖ := by
                gcongr
          _ = ‖d‖ / 2 := by ring
      have hGapLower : ‖d‖ / 2 ≤ ‖d - y‖ :=
        pythagoreanGapNorm_half_of_comparison_le_half hyHalf hPythag
      have hErrorSmall :
          2 * M * ‖d‖ * ‖y‖ ≤ δ * ‖d‖ ^ (2 : ℕ) / 8 := by
        have hMul :
            2 * M * ‖d‖ * ‖y‖ ≤ 2 * M * ‖d‖ * (ε * ‖d‖) := by
          gcongr
        have hScale :
            2 * M * ‖d‖ * (ε * ‖d‖) ≤
              2 * M * ‖d‖ * ((δ / (16 * M)) * ‖d‖) := by
          gcongr
        have hRewrite :
            2 * M * ‖d‖ * ((δ / (16 * M)) * ‖d‖) = δ * ‖d‖ ^ (2 : ℕ) / 8 := by
          field_simp [hM_pos.ne']
          ring
        rw [hRewrite] at hScale
        exact le_trans hMul hScale
      have hCurv :
          δ * ‖d - y‖ ^ (2 : ℕ) ≤
            inner ℝ (d - y) (method.hessianOperator (κ t) (d - y)) :=
        hNullspaceCurvatureActual (κ t) hk (d - y) hGapNull
      have hQuadratic :
          δ * ‖d‖ ^ (2 : ℕ) / 8 ≤
            inner ℝ d (method.hessianOperator (κ t) d) := by
        exact
          quadraticLowerBound_of_nullspaceGap
            hδ
            hdNormPos
            hCurv
            (hHessianBound (κ t))
            le_rfl
            (pythagoreanGapNorm_le hPythag)
            hGapLower
            hErrorSmall
      have hStageGapCurv : νCurv * ‖d‖ ^ (2 : ℕ) ≤ stageGap := by
        dsimp [νCurv, stageGap]
        have hPenaltyNonneg :
            0 ≤
              method.initialSigma *
                ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) := by
          exact mul_nonneg method.initialSigma_pos.le (sq_nonneg _)
        nlinarith
      have hStageGap : ν * ‖d‖ ^ (2 : ℕ) ≤ stageGap := by
        have hMul :
            ν * ‖d‖ ^ (2 : ℕ) ≤ νCurv * ‖d‖ ^ (2 : ℕ) := by
          gcongr
          exact min_le_left _ _
        exact le_trans hMul hStageGapCurv
      nlinarith [hSlopeMain', hStageGap]
    · have hyLarge : ε * ‖d‖ < ‖y‖ := lt_of_not_ge hySmall
      have hConstraintLarge :
          γ * ε * ‖d‖ <
            ‖problem.constraintVector (method.iterate (κ t))‖ := by
        have hγε_nonneg : 0 ≤ γ * ε := by positivity
        nlinarith
      have hConstraintLargeSq :
          (γ * ε) ^ (2 : ℕ) * ‖d‖ ^ (2 : ℕ) ≤
            ‖problem.constraintVector (method.iterate (κ t))‖ ^ (2 : ℕ) := by
        have hLeftNonneg : 0 ≤ γ * ε * ‖d‖ := by positivity
        have hConstraintLargeSq' :
            (γ * ε * ‖d‖) * (γ * ε * ‖d‖) ≤
              ‖problem.constraintVector (method.iterate (κ t))‖ *
                ‖problem.constraintVector (method.iterate (κ t))‖ := by
          exact
            mul_le_mul
              hConstraintLarge.le
              hConstraintLarge.le
              hLeftNonneg
              (norm_nonneg _)
        simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hConstraintLargeSq'
      have hStageGapPenaltyLarge : νPenalty * ‖d‖ ^ (2 : ℕ) ≤ stageGap := by
        dsimp [νPenalty]
        nlinarith [hPenaltyLower, hConstraintLargeSq, method.initialSigma_pos]
      have hStageGap : ν * ‖d‖ ^ (2 : ℕ) ≤ stageGap := by
        have hMul :
            ν * ‖d‖ ^ (2 : ℕ) ≤ νPenalty * ‖d‖ ^ (2 : ℕ) := by
          gcongr
          exact min_le_right _ _
        exact le_trans hMul hStageGapPenaltyLarge
      nlinarith [hSlopeMain', hStageGap]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: one uniform tail bound controls Fletcher's frozen
multiplier estimates at both endpoints of the full-step trial segment. -/
private lemma eventually_boundedFullStepEndpointMultiplierTail
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {κ : ℕ → ℕ} {xStar : Point n}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xStar))
    (hTrialTail :
      Tendsto
        (fun t : ℕ ↦ method.iterate (κ t) + method.searchDirection (κ t))
        atTop
        (nhds xStar)) :
    ∃ L : ℝ, 0 < L ∧
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t))‖ ≤ L ∧
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t) + method.searchDirection (κ t))‖ ≤ L := by
  have hGradientBaseTail :
      Tendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κ t)))
        atTop
        (nhds (gradient problem.objective xStar)) := by
    -- Continuity of the objective gradient transports the base-point tail.
    exact (objectiveGradient_continuous problem hObjectiveC1).continuousAt.tendsto.comp hxTail
  have hGradientTrialTail :
      Tendsto
        (fun t : ℕ ↦
          gradient problem.objective
            (method.iterate (κ t) + method.searchDirection (κ t)))
        atTop
        (nhds (gradient problem.objective xStar)) := by
    -- The same continuity controls the full-step trial endpoints.
    exact
      (objectiveGradient_continuous problem hObjectiveC1).continuousAt.tendsto.comp
        hTrialTail
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦ gradient problem.objective (method.iterate (κ t)))
        hGradientBaseTail with
    ⟨Gbase, hGbasePos, KGbase, hGbase⟩
  rcases
      eventualNormBoundOfTendsto
        (fun t : ℕ ↦
          gradient problem.objective
            (method.iterate (κ t) + method.searchDirection (κ t)))
        hGradientTrialTail with
    ⟨Gtrial, hGtrialPos, KGtrial, hGtrial⟩
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] LagrangeNewtonMultiplier m →L[ℝ] Point n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (LagrangeNewtonMultiplier m →ₗ[ℝ] Point n))).trans
      LinearMap.toContinuousLinearMap
  let AField : Point n → LagrangeNewtonMultiplier m →L[ℝ] Point n := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAFieldCont : ContinuousAt AField xStar := by
    -- The Jacobian matrix field is continuous under the global `C¹` hypotheses.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (whp_constraintGradientMatrix_continuous problem hConstraintC1).continuousAt
  have hAstar : secondOrderCorrectionJacobianHasFullColumnRankAt AField xStar := by
    intro y₁ y₂ hEq
    have hEq' :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) y₁ =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) y₂ := by
      simpa [AField, matrixToCLM] using hEq
    exact hA_fullColumnRank xStar hEq'
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        (fun t : ℕ ↦ method.iterate (κ t))
        xStar
        AField
        hxTail
        hAFieldCont
        hAstar with
    ⟨γbase, hγbasePos, Kγbase, hγbase⟩
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        (fun t : ℕ ↦ method.iterate (κ t) + method.searchDirection (κ t))
        xStar
        AField
        hTrialTail
        hAFieldCont
        hAstar with
    ⟨γtrial, hγtrialPos, Kγtrial, hγtrial⟩
  let L : ℝ := Gbase / γbase + Gtrial / γtrial + 1
  have hLPos : 0 < L := by
    dsimp [L]
    positivity
  let K : ℕ := max (max KGbase KGtrial) (max Kγbase Kγtrial)
  refine ⟨L, hLPos, K, ?_⟩
  intro t ht
  have hBaseTail :
      max KGbase KGtrial ≤ t := le_trans (Nat.le_max_left _ _) ht
  have hGammaTail :
      max Kγbase Kγtrial ≤ t := le_trans (Nat.le_max_right _ _) ht
  have hKGbase : KGbase ≤ t := le_trans (Nat.le_max_left _ _) hBaseTail
  have hKGtrial : KGtrial ≤ t := le_trans (Nat.le_max_right _ _) hBaseTail
  have hKγbase : Kγbase ≤ t := le_trans (Nat.le_max_left _ _) hGammaTail
  have hKγtrial : Kγtrial ≤ t := le_trans (Nat.le_max_right _ _) hGammaTail
  have hBaseScaled :
      γbase *
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t))‖ ≤
        ‖gradient problem.objective (method.iterate (κ t))‖ := by
    -- The base-point Jacobian lower bound controls the base-point frozen multiplier.
    refine
      fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
        problem
        pseudoinverseField
        hPseudoInv
        ?_
    intro lam
    simpa [AField, matrixToCLM] using hγbase hKγbase lam
  have hTrialScaled :
      γtrial *
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t) + method.searchDirection (κ t))‖ ≤
        ‖gradient problem.objective (method.iterate (κ t) + method.searchDirection (κ t))‖ := by
    -- The same lower-bound route works at the full-step trial endpoint.
    refine
      fletcherMultiplierEstimate_norm_mul_le_of_jacobianLowerBound
        problem
        pseudoinverseField
        hPseudoInv
        ?_
    intro lam
    simpa [AField, matrixToCLM] using hγtrial hKγtrial lam
  have hBaseBound :
      ‖fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate (κ t))‖ ≤
        Gbase / γbase := by
    have hGradBound := hGbase hKGbase
    have hScaledLe :
        γbase *
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (method.iterate (κ t))‖ ≤
          Gbase := le_trans hBaseScaled hGradBound
    exact
      (le_div_iff₀ hγbasePos).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hScaledLe
  have hTrialBound :
      ‖fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate (κ t) + method.searchDirection (κ t))‖ ≤
        Gtrial / γtrial := by
    have hGradBound := hGtrial hKGtrial
    have hScaledLe :
        γtrial *
            ‖fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (method.iterate (κ t) + method.searchDirection (κ t))‖ ≤
          Gtrial := le_trans hTrialScaled hGradBound
    exact
      (le_div_iff₀ hγtrialPos).2 <| by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hScaledLe
  have hBaseToL : Gbase / γbase ≤ L := by
    dsimp [L]
    have : 0 ≤ Gtrial / γtrial + 1 := by positivity
    nlinarith
  have hTrialToL : Gtrial / γtrial ≤ L := by
    dsimp [L]
    have : 0 ≤ Gbase / γbase + 1 := by positivity
    nlinarith
  -- One common tail bound now controls both frozen endpoint multipliers.
  exact ⟨le_trans hBaseBound hBaseToL, le_trans hTrialBound hTrialToL⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: along any convergent primal/multiplier subsequence, the
Fletcher normal equation passes to the corresponding limit point. -/
private lemma fletcherMultiplierEstimateNormalEquation_limit
    (problem : EqualityConstrainedProblem n m)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {u : ℕ → Point n} {lam : ℕ → LagrangeNewtonMultiplier m}
    {xLim : Point n} {lamLim : LagrangeNewtonMultiplier m}
    (hu : Tendsto u atTop (nhds xLim))
    (hlam : Tendsto lam atTop (nhds lamLim))
    (hEq :
      ∀ t : ℕ,
        Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (u t)).transpose *
              problem.constraintGradientMatrix (u t))
            (lam t) =
          Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (u t)).transpose)
            (gradient problem.objective (u t))) :
    Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix xLim).transpose * problem.constraintGradientMatrix xLim)
        lamLim =
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix xLim).transpose)
        (gradient problem.objective xLim) := by
  let matrixToCLM :
      Matrix (Fin m) (Fin m) ℝ →ₗ[ℝ]
        LagrangeNewtonMultiplier m →L[ℝ] LagrangeNewtonMultiplier m :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin m) (Fin m) ℝ ≃ₗ[ℝ]
          (LagrangeNewtonMultiplier m →ₗ[ℝ] LagrangeNewtonMultiplier m))).trans
      LinearMap.toContinuousLinearMap
  let transposeMatrixToCLM :
      Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Point n →L[ℝ] LagrangeNewtonMultiplier m :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Point n →ₗ[ℝ] LagrangeNewtonMultiplier m))).trans
      LinearMap.toContinuousLinearMap
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hTransposeMatrixToCLMCont : Continuous transposeMatrixToCLM :=
    transposeMatrixToCLM.continuous_of_finiteDimensional
  have hConstraintMatrixCont :
      Continuous fun x : Point n ↦ problem.constraintGradientMatrix x :=
    whp_constraintGradientMatrix_continuous problem hConstraintC1
  have hAdjointMatrixCont :
      Continuous fun x : Point n ↦ (problem.constraintGradientMatrix x).transpose := by
    -- The adjoint matrix field is the continuous transpose of the Jacobian matrix field.
    simpa using hConstraintMatrixCont.matrix_transpose
  have hNormalMatrixCont :
      Continuous fun x : Point n ↦
        (problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x := by
    -- The normal matrix is the product of the continuous transpose field and the Jacobian field.
    exact hAdjointMatrixCont.matrix_mul hConstraintMatrixCont
  have hNormalCLMCont :
      Continuous fun x : Point n ↦
        matrixToCLM
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x) := by
    exact hMatrixToCLMCont.comp hNormalMatrixCont
  have hAdjointCLMCont :
      Continuous fun x : Point n ↦
        transposeMatrixToCLM ((problem.constraintGradientMatrix x).transpose) := by
    exact hTransposeMatrixToCLMCont.comp hAdjointMatrixCont
  have hGradientCont :
      Continuous fun x : Point n ↦ gradient problem.objective x :=
    objectiveGradient_continuous problem hObjectiveC1
  let leftNormalMap : Point n × LagrangeNewtonMultiplier m → LagrangeNewtonMultiplier m :=
    fun p : Point n × LagrangeNewtonMultiplier m ↦
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix p.1).transpose * problem.constraintGradientMatrix p.1)
        p.2
  have hLeftCont : Continuous leftNormalMap := by
    -- Evaluate the continuous normal-operator field on the convergent multiplier sequence.
    simpa [leftNormalMap, matrixToCLM] using
      Continuous.clm_apply (hNormalCLMCont.comp continuous_fst) continuous_snd
  let rightAdjointMap : Point n → LagrangeNewtonMultiplier m :=
    fun x : Point n ↦
      Matrix.toEuclideanLin
        ((problem.constraintGradientMatrix x).transpose)
        (gradient problem.objective x)
  have hRightCont : Continuous rightAdjointMap := by
    -- The right-hand side is the Jacobian-adjoint field applied to the continuous gradient.
    simpa [rightAdjointMap, transposeMatrixToCLM] using
      Continuous.clm_apply hAdjointCLMCont hGradientCont
  have hPair :
      Tendsto (fun t : ℕ ↦ (u t, lam t)) atTop (nhds (xLim, lamLim)) := by
    exact hu.prodMk_nhds hlam
  have hLeftT :
      Tendsto
        (fun t : ℕ ↦ leftNormalMap (u t, lam t))
        atTop
        (nhds
          (leftNormalMap (xLim, lamLim))) := by
    exact hLeftCont.continuousAt.tendsto.comp hPair
  have hRightT :
      Tendsto
        (fun t : ℕ ↦ rightAdjointMap (u t))
        atTop
        (nhds (rightAdjointMap xLim)) := by
    exact hRightCont.continuousAt.tendsto.comp hu
  have hEqFun :
      (fun t : ℕ ↦ leftNormalMap (u t, lam t)) =
      (fun t : ℕ ↦ rightAdjointMap (u t)) := by
    funext t
    exact hEq t
  rw [hEqFun] at hLeftT
  simpa [leftNormalMap, rightAdjointMap] using tendsto_nhds_unique hLeftT hRightT

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: under full column rank, the Fletcher normal equation at a
fixed point has a unique multiplier solution. -/
private lemma fletcherMultiplierEstimateNormalEquation_unique
    (problem : EqualityConstrainedProblem n m)
    (hA_fullColumnRank :
      ∀ x : Point n, Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {x : Point n} {lam₁ lam₂ : LagrangeNewtonMultiplier m}
    (hLam₁ :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
          lam₁ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x))
    (hLam₂ :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose * problem.constraintGradientMatrix x)
          lam₂ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix x).transpose)
          (gradient problem.objective x)) :
    lam₁ = lam₂ := by
  let A : Matrix (Fin n) (Fin m) ℝ := problem.constraintGradientMatrix x
  let diff : LagrangeNewtonMultiplier m := lam₁ - lam₂
  have hSub :
      Matrix.toEuclideanLin (A.transpose * A) diff = 0 := by
    -- Subtract the two normal equations to isolate the homogeneous kernel relation.
    calc
      Matrix.toEuclideanLin (A.transpose * A) diff
          = Matrix.toEuclideanLin (A.transpose * A) lam₁ -
              Matrix.toEuclideanLin (A.transpose * A) lam₂ := by
                simp [diff]
      _ = 0 := by rw [hLam₁, hLam₂, sub_self]
  have hAdjointZero :
      Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A diff) = 0 := by
    -- Repackage the homogeneous relation as the vanishing of `A(x)ᵀ (A(x) diff)`.
    simpa [A, diff, toEuclideanLin_mul_apply] using hSub
  have hImageZero :
      Matrix.toEuclideanLin A diff = 0 := by
    have hDotZero :
        dotProduct (Matrix.toEuclideanLin A diff) (Matrix.toEuclideanLin A diff) = 0 := by
      calc
        dotProduct (Matrix.toEuclideanLin A diff) (Matrix.toEuclideanLin A diff)
            = dotProduct diff (Matrix.toEuclideanLin A.transpose (Matrix.toEuclideanLin A diff)) := by
                simpa using
                  dotProduct_toEuclideanLin_eq_transpose
                    A
                    diff
                    (Matrix.toEuclideanLin A diff)
        _ = 0 := by rw [hAdjointZero]; simp
    have hNormSqZero : ‖Matrix.toEuclideanLin A diff‖ ^ (2 : ℕ) = 0 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simpa [dotProduct, pow_two] using hDotZero
    have hNormZero : ‖Matrix.toEuclideanLin A diff‖ = 0 := by
      nlinarith [norm_nonneg (Matrix.toEuclideanLin A diff), hNormSqZero]
    exact norm_eq_zero.mp hNormZero
  have hDiffZero : diff = 0 := by
    exact hA_fullColumnRank x <| by simpa [A, diff] using hImageZero
  simpa [diff] using sub_eq_zero.mp hDiffZero

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once both full-step endpoints converge to the same limit,
their Fletcher multipliers converge to the same unique normal-equation solution. -/
private lemma fullStepEndpointMultiplierDifference_tendsto_zero
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {κ : ℕ → ℕ} {xStar : Point n}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xStar))
    (hTrialTail :
      Tendsto
        (fun t : ℕ ↦ method.iterate (κ t) + method.searchDirection (κ t))
        atTop
        (nhds xStar)) :
    Tendsto
      (fun t : ℕ ↦
        fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t) + method.searchDirection (κ t)) -
          fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t)))
      atTop
      (nhds (0 : LagrangeNewtonMultiplier m)) := by
  let xBase : ℕ → Point n := fun t : ℕ ↦ method.iterate (κ t)
  let xTrial : ℕ → Point n := fun t : ℕ ↦
    method.iterate (κ t) + method.searchDirection (κ t)
  let lambdaBase : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (xBase t)
  let lambdaTrial : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (xTrial t)
  let deltaLambda : ℕ → LagrangeNewtonMultiplier m := fun t : ℕ ↦
    lambdaTrial t - lambdaBase t
  have hEndpointBound :
      ∃ L : ℝ, 0 < L ∧
        ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
          ‖lambdaBase t‖ ≤ L ∧ ‖lambdaTrial t‖ ≤ L := by
    rcases
        eventually_boundedFullStepEndpointMultiplierTail
          problem
          method
          hObjectiveC1
          hConstraintC1
          hA_fullColumnRank
          pseudoinverseField
          hPseudoInv
          hxTail
          hTrialTail with
      ⟨L, hLPos, K, hK⟩
    refine ⟨L, hLPos, K, ?_⟩
    intro t ht
    simpa [xBase, xTrial, lambdaBase, lambdaTrial] using hK ht
  by_contra hNot
  rcases
      frequentlyNormGe_of_not_tendsto_zero
        deltaLambda
        hNot with
    ⟨η, hη, hFreq⟩
  obtain ⟨τ, hτ, hτNorm⟩ := Filter.extraction_of_frequently_atTop hFreq
  rcases hEndpointBound with ⟨L, _hLPos, Kbound, hBound⟩
  let ρ : ℕ → ℕ := fun t : ℕ ↦ τ (Kbound + t)
  have hρ : StrictMono ρ := by
    intro a b hab
    simpa [ρ, Nat.add_comm] using hτ (Nat.add_lt_add_left hab Kbound)
  have hρ_ge : ∀ t : ℕ, Kbound ≤ ρ t := by
    intro t
    simpa [ρ, Nat.add_comm] using
      (show Kbound ≤ τ (Kbound + t) from
      le_trans
        (Nat.le_add_right Kbound t)
        (selfLeOfStrictMonoNat hτ (Kbound + t)))
  have hρNorm : ∀ t : ℕ, η ≤ ‖deltaLambda (ρ t)‖ := by
    intro t
    exact hτNorm (Kbound + t)
  have hBaseBoundRho : ∀ t : ℕ, ‖lambdaBase (ρ t)‖ ≤ L := by
    intro t
    exact (hBound (hρ_ge t)).1
  have hTrialBoundRho : ∀ t : ℕ, ‖lambdaTrial (ρ t)‖ ≤ L := by
    intro t
    exact (hBound (hρ_ge t)).2
  have hDeltaBoundRho : ∀ t : ℕ, ‖deltaLambda (ρ t)‖ ≤ 2 * L := by
    intro t
    have hSubLe :
        ‖lambdaTrial (ρ t) - lambdaBase (ρ t)‖ ≤
          ‖lambdaTrial (ρ t)‖ + ‖lambdaBase (ρ t)‖ := by
      exact norm_sub_le _ _
    have hUpper :
        ‖lambdaTrial (ρ t)‖ + ‖lambdaBase (ρ t)‖ ≤ 2 * L := by
      linarith [hTrialBoundRho t, hBaseBoundRho t]
    exact le_trans hSubLe hUpper
  have hBaseBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ lambdaBase (ρ t)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : LagrangeNewtonMultiplier m)).2 ?_
    refine ⟨L, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hBaseBoundRho t
  have hDeltaBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ deltaLambda (ρ t)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : LagrangeNewtonMultiplier m)).2 ?_
    refine ⟨2 * L, ?_⟩
    rintro _ ⟨t, rfl⟩
    simpa [Metric.mem_closedBall, dist_eq_norm] using hDeltaBoundRho t
  obtain ⟨lambdaBaseBar, _hLambdaBaseBar, φ, hφ, hLambdaBaseTendsto⟩ :=
    tendsto_subseq_of_bounded hBaseBounded (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  have hDeltaAlongBaseBounded :
      Bornology.IsBounded (Set.range fun t : ℕ ↦ deltaLambda (ρ (φ t))) :=
    hDeltaBounded.subset <| by
      rintro _ ⟨t, rfl⟩
      exact ⟨φ t, rfl⟩
  obtain ⟨deltaBar, _hDeltaBar, ψ, hψ, hDeltaTendsto⟩ :=
    tendsto_subseq_of_bounded hDeltaAlongBaseBounded (fun t : ℕ ↦ by exact ⟨t, rfl⟩)
  let ω : ℕ → ℕ := fun t : ℕ ↦ ρ (φ (ψ t))
  have hω : StrictMono ω := hρ.comp (hφ.comp hψ)
  have hxOmega :
      Tendsto (fun t : ℕ ↦ xBase (ω t)) atTop (nhds xStar) := by
    exact hxTail.comp hω.tendsto_atTop
  have hTrialOmega :
      Tendsto (fun t : ℕ ↦ xTrial (ω t)) atTop (nhds xStar) := by
    exact hTrialTail.comp hω.tendsto_atTop
  have hLambdaBaseOmega :
      Tendsto (fun t : ℕ ↦ lambdaBase (ω t)) atTop (nhds lambdaBaseBar) := by
    -- Reuse the extracted convergent subsequence of the base endpoint multipliers.
    have hOmegaEq :
        (fun t : ℕ ↦ lambdaBase (ω t)) =
          ((fun t : ℕ ↦ lambdaBase (ρ (φ t))) ∘ ψ) := by
      funext t
      simp [ω]
    rw [hOmegaEq]
    exact hLambdaBaseTendsto.comp hψ.tendsto_atTop
  have hDeltaOmega :
      Tendsto (fun t : ℕ ↦ deltaLambda (ω t)) atTop (nhds deltaBar) := by
    -- A further bounded refinement captures the limit of the endpoint multiplier difference.
    have hOmegaEq :
        (fun t : ℕ ↦ deltaLambda (ω t)) =
          ((fun t : ℕ ↦ deltaLambda (ρ (φ t))) ∘ ψ) := by
      funext t
      simp [ω]
    rw [hOmegaEq]
    exact hDeltaTendsto
  have hLambdaTrialOmega :
      Tendsto (fun t : ℕ ↦ lambdaTrial (ω t)) atTop (nhds (lambdaBaseBar + deltaBar)) := by
    have hSum :
        Tendsto
          (fun t : ℕ ↦ deltaLambda (ω t) + lambdaBase (ω t))
          atTop
          (nhds (deltaBar + lambdaBaseBar)) := by
      exact hDeltaOmega.add hLambdaBaseOmega
    have hTrialEq :
        (fun t : ℕ ↦ lambdaTrial (ω t)) =
          (fun t : ℕ ↦ deltaLambda (ω t) + lambdaBase (ω t)) := by
      funext t
      simp [deltaLambda, ω, add_comm, sub_eq_add_neg]
    rw [hTrialEq]
    simpa [add_comm] using hSum
  have hBaseNormal :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xStar).transpose * problem.constraintGradientMatrix xStar)
          lambdaBaseBar =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xStar).transpose)
          (gradient problem.objective xStar) := by
    -- The base endpoint multipliers satisfy the normal equation along the convergent subsubsequence.
    refine
      fletcherMultiplierEstimateNormalEquation_limit
        problem
        hObjectiveC1
        hConstraintC1
        hxOmega
        hLambdaBaseOmega
        ?_
    intro t
    exact
      fletcherMultiplierEstimateNormalEquation
        problem
        pseudoinverseField
        hPseudoInv
        (xBase (ω t))
  have hTrialNormal :
      Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xStar).transpose * problem.constraintGradientMatrix xStar)
          (lambdaBaseBar + deltaBar) =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix xStar).transpose)
          (gradient problem.objective xStar) := by
    -- The same limit equation holds at the full-step trial endpoints because they share the
    -- same primal limit point.
    refine
      fletcherMultiplierEstimateNormalEquation_limit
        problem
        hObjectiveC1
        hConstraintC1
        hTrialOmega
        hLambdaTrialOmega
        ?_
    intro t
    exact
      fletcherMultiplierEstimateNormalEquation
        problem
        pseudoinverseField
        hPseudoInv
        (xTrial (ω t))
  have hDeltaZero : deltaBar = 0 := by
    have hUnique :
        lambdaBaseBar = lambdaBaseBar + deltaBar := by
      exact
        fletcherMultiplierEstimateNormalEquation_unique
          problem
          hA_fullColumnRank
          (x := xStar)
          (lam₁ := lambdaBaseBar)
          (lam₂ := lambdaBaseBar + deltaBar)
          hBaseNormal
          hTrialNormal
    have hShifted :
        0 = deltaBar := by
      simpa using congrArg (fun z : LagrangeNewtonMultiplier m ↦ z - lambdaBaseBar) hUnique
    simpa using hShifted.symm
  have hDeltaOmegaZero :
      Tendsto (fun t : ℕ ↦ deltaLambda (ω t)) atTop (nhds (0 : LagrangeNewtonMultiplier m)) := by
    simpa [hDeltaZero] using hDeltaOmega
  have hEventuallySmall :
      ∀ᶠ t : ℕ in atTop, ‖deltaLambda (ω t)‖ < η := by
    filter_upwards [hDeltaOmegaZero.eventually (Metric.ball_mem_nhds _ hη)] with t ht
    simpa [Metric.mem_ball, dist_eq_norm] using ht
  have hEventuallyFalse : ∀ᶠ t : ℕ in atTop, False := by
    filter_upwards [hEventuallySmall] with t ht
    have hLower : η ≤ ‖deltaLambda (ω t)‖ := by
      exact hρNorm (φ (ψ t))
    linarith
  have : False := by
    rw [Filter.eventually_atTop] at hEventuallyFalse
    rcases hEventuallyFalse with ⟨K, hK⟩
    exact hK K le_rfl
  exact this.elim

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once the full-step endpoint multiplier difference tends
to `0`, it is eventually bounded by any prescribed `ε > 0`. -/
private lemma fullStepEndpointMultiplierDifference_small_eventually
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC1 : ContDiff ℝ 1 problem.objective)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    (hA_fullColumnRank :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    (pseudoinverseField : Point n → Matrix (Fin m) (Fin n) ℝ)
    (hPseudoInv :
      isConstraintJacobianPseudoInverseField problem.constraintVector pseudoinverseField)
    {κ : ℕ → ℕ} {xStar : Point n}
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xStar))
    (hTrialTail :
      Tendsto
        (fun t : ℕ ↦ method.iterate (κ t) + method.searchDirection (κ t))
        atTop
        (nhds xStar)) :
    ∀ {ε : ℝ}, 0 < ε →
      ∃ K : ℕ, ∀ ⦃t : ℕ⦄, K ≤ t →
        ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t) + method.searchDirection (κ t)) -
          fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t))‖ ≤ ε := by
  have hTendsto :
      Tendsto
        (fun t : ℕ ↦
          fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t) + method.searchDirection (κ t)) -
            fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ t)))
        atTop
        (nhds (0 : LagrangeNewtonMultiplier m)) :=
    fullStepEndpointMultiplierDifference_tendsto_zero
      problem
      method
      hObjectiveC1
      hConstraintC1
      hA_fullColumnRank
      pseudoinverseField
      hPseudoInv
      hxTail
      hTrialTail
  intro ε hε
  have hSmall :
      ∀ᶠ t : ℕ in atTop,
        fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t) + method.searchDirection (κ t)) -
          fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t)) ∈
          Metric.ball (0 : LagrangeNewtonMultiplier m) ε :=
    hTendsto.eventually (Metric.ball_mem_nhds _ hε)
  rw [Filter.eventually_atTop] at hSmall
  rcases hSmall with ⟨K, hK⟩
  refine ⟨K, ?_⟩
  intro t ht
  have hBall :
      fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate (κ t) + method.searchDirection (κ t)) -
        fletcherMultiplierEstimate1023
          problem.objective
          pseudoinverseField
          (method.iterate (κ t)) ∈
        Metric.ball (0 : LagrangeNewtonMultiplier m) ε :=
    hK t ht
  have hLt :
      ‖fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t) + method.searchDirection (κ t)) -
          fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (method.iterate (κ t))‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm, sub_eq_add_neg] using hBall
  exact hLt.le

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the no-termination trial tail already forces feasibility
at the limit point `xStar`. -/
private lemma limitConstraintVector_eq_zero_of_trialTail
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hConstraintC1 : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i))
    {xStar : Point n}
    {κ : ℕ → ℕ}
    (hκPos : ∀ t : ℕ, 1 ≤ κ t)
    (hxTail :
      Tendsto (fun t : ℕ ↦ method.iterate (κ t)) atTop (nhds xStar))
    (hdTail :
      Tendsto (fun t : ℕ ↦ method.searchDirection (κ t)) atTop (nhds (0 : Point n))) :
    problem.constraintVector xStar = 0 := by
  rcases method.isFor with
    ⟨_pseudoinverseField, _hPseudoInv, _hSubproblemObjective, hConstraintValue, _hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  have hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    funext lam
    exact hConstraintJacobianRaw x lam
  have hConstraintTail :
      Tendsto
        (fun t : ℕ ↦ problem.constraintVector (method.iterate (κ t)))
        atTop
        (nhds (problem.constraintVector xStar)) := by
    have hConstraintContinuous : Continuous problem.constraintVector := by
      -- Continuity of the vector-valued constraint owner is coordinatewise continuity.
      have hCoordContinuous :
          Continuous (fun x : Point n ↦ fun i : Fin m ↦ problem.constraint i x) :=
        continuous_pi fun i ↦ (hConstraintC1 i).continuous
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).comp hCoordContinuous
    exact hConstraintContinuous.continuousAt.tendsto.comp hxTail
  have hActionTail :
      Tendsto
        (fun t : ℕ ↦
          Matrix.toEuclideanLin
            (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
            (method.searchDirection (κ t)))
        atTop
        (nhds (0 : LagrangeNewtonMultiplier m)) := by
    have hActionCoord :
        Tendsto
          (fun t : ℕ ↦
            fun i : Fin m ↦
              ((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
                  (method.searchDirection (κ t))).ofLp i))
          atTop
          (nhds (0 : Fin m → ℝ)) := by
      rw [tendsto_pi_nhds]
      intro i
      have hGradientContinuous : Continuous (gradient (problem.constraint i)) := by
        -- `ContDiff` of one scalar constraint gives continuity of its Euclidean gradient.
        have hGradientAux :
            Continuous
              (fun x : Point n ↦
                (InnerProductSpace.toDual ℝ (Point n)).symm
                  (fderiv ℝ (problem.constraint i) x)) :=
          (InnerProductSpace.toDual ℝ (Point n)).symm.continuous.comp
            ((hConstraintC1 i).continuous_fderiv one_ne_zero)
        change
          Continuous
            (fun x : Point n ↦
              (InnerProductSpace.toDual ℝ (Point n)).symm
                (fderiv ℝ (problem.constraint i) x))
        exact hGradientAux
      have hGradientIterate :
          Tendsto
            (fun t : ℕ ↦
              gradient (problem.constraint i) (method.iterate (κ t)))
            atTop
            (nhds (gradient (problem.constraint i) xStar)) := by
        exact hGradientContinuous.continuousAt.tendsto.comp hxTail
      have hInnerTail :
          Tendsto
            (fun t : ℕ ↦
              inner ℝ
                (gradient (problem.constraint i) (method.iterate (κ t)))
                (method.searchDirection (κ t)))
            atTop
            (nhds
              (inner ℝ (gradient (problem.constraint i) xStar)
                (0 : Point n))) := by
        exact
          continuous_inner.continuousAt.tendsto.comp
            (hGradientIterate.prodMk_nhds hdTail)
      have hCoordEq :
          (fun t : ℕ ↦
            ((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
                (method.searchDirection (κ t))).ofLp i)) =
            fun t : ℕ ↦
              inner ℝ
                (gradient (problem.constraint i) (method.iterate (κ t)))
                (method.searchDirection (κ t)) := by
        funext t
        calc
          ((Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
              (method.searchDirection (κ t))).ofLp i)
              =
            (((problem.constraintGradientMatrix (method.iterate (κ t))).transpose).mulVec
              (method.searchDirection (κ t)).ofLp) i := by
                rw [Matrix.toLpLin_apply]
          _ = dotProduct
                ((gradient (problem.constraint i) (method.iterate (κ t))).ofLp)
                (method.searchDirection (κ t)).ofLp := by
                simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply,
                  Matrix.mulVec, dotProduct, Matrix.transpose_apply]
          _ = inner ℝ
                (gradient (problem.constraint i) (method.iterate (κ t)))
                (method.searchDirection (κ t)) := by
                rw [EuclideanSpace.inner_eq_star_dotProduct]
                simp only [star_trivial]
                rw [dotProduct_comm]
      have hCoordTail :
          Tendsto
            (fun t : ℕ ↦
              ((Matrix.toEuclideanLin
                  (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
                  (method.searchDirection (κ t))).ofLp i))
            atTop
            (nhds (0 : ℝ)) := by
        have hInnerTailZero :
            Tendsto
              (fun t : ℕ ↦
                inner ℝ
                  (gradient (problem.constraint i) (method.iterate (κ t)))
                  (method.searchDirection (κ t)))
              atTop
              (nhds (0 : ℝ)) := by
          simpa using hInnerTail
        exact hCoordEq.symm ▸ hInnerTailZero
      simpa using hCoordTail
    have hActionTail' :
        Tendsto
          (fun t : ℕ ↦
            WithLp.toLp 2
              (fun i : Fin m ↦
                (((problem.constraintGradientMatrix (method.iterate (κ t))).transpose).mulVec
                  (method.searchDirection (κ t)).ofLp) i))
          atTop
          (nhds (WithLp.toLp 2 (0 : Fin m → ℝ))) := by
      exact (PiLp.continuous_toLp 2 (fun _ : Fin m ↦ ℝ)).continuousAt.tendsto.comp hActionCoord
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hActionTail'
  have hZeroTail :
      Tendsto
        (fun t : ℕ ↦
          problem.constraintVector (method.iterate (κ t)) +
            Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
              (method.searchDirection (κ t)))
        atTop
        (nhds (0 : LagrangeNewtonMultiplier m)) := by
    -- Route correction: normalize the stage-feasibility equation first, then take limits.
    refine Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [Filter.Eventually.of_forall fun t ↦
      (stageFeasible_iff_matrixFeasible
        problem
        method.toSmoothExactPenaltyMethod
        hConstraintJacobian
        (κ t)
        (method.searchDirection (κ t))).1
        (searchDirection_stageFeasible method.toSmoothExactPenaltyMethod (hκPos t))] with t ht
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff] at ht
    simpa [hConstraintValue (κ t), add_comm] using ht.symm
  have hSumTail :
      Tendsto
        (fun t : ℕ ↦
          problem.constraintVector (method.iterate (κ t)) +
            Matrix.toEuclideanLin
              (problem.constraintGradientMatrix (method.iterate (κ t))).transpose
              (method.searchDirection (κ t)))
        atTop
        (nhds (problem.constraintVector xStar + 0)) := by
    -- The constraint residual and the Jacobian action converge separately.
    exact hConstraintTail.add hActionTail
  have :
      problem.constraintVector xStar + 0 = 0 := by
    exact tendsto_nhds_unique hSumTail hZeroTail
  simpa using this

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the original source little-`o` hypothesis already forces
the shifted actual iterate error to be `O(‖d‖)` and the shifted actual trial error to be
little-`o(‖d‖)`. -/
private lemma shiftedTailScaleBridge_of_sourceTrialLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    {xStar : Point n}
    (κ : ℕ → ℕ)
    (hκ : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    (fun i : ℕ ↦ ‖method.iterate (κ (i + 1)) - xStar‖) =O[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖) ∧
      (fun i : ℕ ↦
        ‖method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖) := by
  let xErr : ℕ → Point n := fun i ↦ method.iterate (κ (i + 1)) - xStar
  let dSeq : ℕ → Point n := fun i ↦ method.searchDirection (κ (i + 1))
  let trialErr : ℕ → Point n := fun i ↦
    method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)) - xStar
  have hShiftSourceTrialSmall :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ (i + 1)) + method.sourceSearchDirection (κ (i + 1)) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ (i + 1)) - xStar‖) := by
    refine (htrial.comp_tendsto (Filter.tendsto_add_atTop_nat 1)).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun i ↦ rfl
    · exact Filter.Eventually.of_forall fun i ↦ rfl
  have hShiftIterateEq :
      (fun i : ℕ ↦ ‖method.iterate (κ (i + 1)) - xStar‖) =ᶠ[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ (i + 1)) - xStar‖) := by
    refine Filter.Eventually.of_forall ?_
    intro i
    have hPos : 1 ≤ κ (i + 1) := by
      have hPosLt : 0 < κ (i + 1) := lt_of_le_of_lt (Nat.zero_le _) (hκ (Nat.zero_lt_succ i))
      exact Nat.succ_le_of_lt hPosLt
    have hNoUpTo :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ (i + 1) ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hEq :
        method.sourceIterate (κ (i + 1)) = method.iterate (κ (i + 1)) :=
      SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
        method.toSmoothExactPenaltyMethod
        hNoUpTo
    simp [hEq]
  have hShiftTrialEq :
      (fun i : ℕ ↦
        ‖method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)) - xStar‖) =ᶠ[atTop]
        (fun i : ℕ ↦
          ‖method.sourceIterate (κ (i + 1)) + method.sourceSearchDirection (κ (i + 1)) - xStar‖) := by
    refine Filter.Eventually.of_forall ?_
    intro i
    have hPos : 1 ≤ κ (i + 1) := by
      have hPosLt : 0 < κ (i + 1) := lt_of_le_of_lt (Nat.zero_le _) (hκ (Nat.zero_lt_succ i))
      exact Nat.succ_le_of_lt hPosLt
    have hNoUpTo :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ (i + 1) ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hIterEq :
        method.sourceIterate (κ (i + 1)) = method.iterate (κ (i + 1)) :=
      SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
        method.toSmoothExactPenaltyMethod
        hNoUpTo
    have hDirEq :
        method.sourceSearchDirection (κ (i + 1)) = method.searchDirection (κ (i + 1)) :=
      SmoothExactPenaltyMethod.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
        method.toSmoothExactPenaltyMethod
        hNoUpTo
    simp [hIterEq, hDirEq]
  have hActualTrialSmall :
      (fun i : ℕ ↦ ‖trialErr i‖) =o[atTop] (fun i : ℕ ↦ ‖xErr i‖) := by
    exact hShiftSourceTrialSmall.congr' hShiftTrialEq.symm hShiftIterateEq.symm
  have hIterateBigO :
      (fun i : ℕ ↦ ‖xErr i‖) =O[atTop] fun i : ℕ ↦ ‖dSeq i‖ := by
    refine Asymptotics.IsBigO.of_bound 2 ?_
    have hHalf :
        ∀ᶠ i : ℕ in atTop, ‖trialErr i‖ ≤ (1 / 2 : ℝ) * ‖xErr i‖ := by
      simpa [trialErr, xErr] using hActualTrialSmall.bound (by positivity : (0 : ℝ) < 1 / 2)
    filter_upwards [hHalf] with i hi
    have hNormDiff :
        |‖xErr i‖ - ‖trialErr i‖| ≤ ‖dSeq i‖ := by
      have hDiffEq : xErr i - trialErr i = -dSeq i := by
        dsimp [xErr, trialErr, dSeq]
        abel_nf
      calc
        |‖xErr i‖ - ‖trialErr i‖| ≤ ‖xErr i - trialErr i‖ := abs_norm_sub_norm_le _ _
        _ = ‖-dSeq i‖ := by rw [hDiffEq]
        _ = ‖dSeq i‖ := by simp
    have hDiffNonneg : 0 ≤ ‖xErr i‖ - ‖trialErr i‖ := by
      nlinarith [hi, norm_nonneg (xErr i)]
    have hHalfLeDiff : (1 / 2 : ℝ) * ‖xErr i‖ ≤ ‖xErr i‖ - ‖trialErr i‖ := by
      nlinarith [hi]
    have hHalfLeStep : (1 / 2 : ℝ) * ‖xErr i‖ ≤ ‖dSeq i‖ := by
      rw [abs_of_nonneg hDiffNonneg] at hNormDiff
      nlinarith [hNormDiff, hHalfLeDiff]
    have hBound : ‖xErr i‖ ≤ 2 * ‖dSeq i‖ := by
      nlinarith [hHalfLeStep]
    simpa [xErr, dSeq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) (norm_nonneg _))] using hBound
  have hTrialStep :
      (fun i : ℕ ↦ ‖trialErr i‖) =o[atTop] fun i : ℕ ↦ ‖dSeq i‖ :=
    hActualTrialSmall.trans_isBigO hIterateBigO
  exact ⟨by simpa [xErr, dSeq] using hIterateBigO, by simpa [trialErr, dSeq] using hTrialStep⟩

omit method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: any chosen segment point `x_i + α_i d_i` with
`α_i ∈ [0, 1]` remains uniformly `O(‖d_i‖)` once the iterate error itself is `O(‖d_i‖)`. -/
private lemma segmentErrorBound_of_unitIntervalChoice
    (method : SmoothExactPenaltyMethodRunFor problem)
    {xStar : Point n}
    {κ : ℕ → ℕ}
    (α : ℕ → ℝ)
    (hIterateErrorBigO :
      (fun i : ℕ ↦ ‖method.iterate (κ i) - xStar‖) =O[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ i)‖))
    (hAlpha :
      ∀ᶠ i : ℕ in atTop, α i ∈ Set.Icc (0 : ℝ) 1) :
    (fun i : ℕ ↦ ‖method.iterate (κ i) + α i • method.searchDirection (κ i) - xStar‖) =O[atTop]
      (fun i : ℕ ↦ ‖method.searchDirection (κ i)‖) := by
  let xErr : ℕ → Point n := fun i ↦ method.iterate (κ i) - xStar
  rcases hIterateErrorBigO.bound with ⟨Craw, hCraw⟩
  let C : ℝ := max Craw 1
  have hC_pos : 0 < C := by
    dsimp [C]
    positivity
  -- Bound the segment point by the iterate error plus one direction term, then absorb the
  -- iterate error with the supplied `Big-O` estimate.
  refine Asymptotics.IsBigO.of_bound (C + 1) ?_
  filter_upwards [hCraw, hAlpha] with i hk hi
  have hk' : ‖xErr i‖ ≤ C * ‖method.searchDirection (κ i)‖ := by
    have hRaw : ‖xErr i‖ ≤ Craw * ‖method.searchDirection (κ i)‖ := by
      simpa [xErr, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hk
    calc
      ‖xErr i‖ ≤ Craw * ‖method.searchDirection (κ i)‖ := hRaw
      _ ≤ C * ‖method.searchDirection (κ i)‖ := by
            gcongr
            exact le_max_left _ _
  have hAlphaAbs : |α i| ≤ 1 := by
    rcases hi with ⟨hα0, hα1⟩
    rw [abs_of_nonneg hα0]
    exact hα1
  have hScaled :
      ‖α i • method.searchDirection (κ i)‖ ≤ ‖method.searchDirection (κ i)‖ := by
    calc
      ‖α i • method.searchDirection (κ i)‖ =
          |α i| * ‖method.searchDirection (κ i)‖ := by
            rw [norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖method.searchDirection (κ i)‖ := by
            gcongr
      _ = ‖method.searchDirection (κ i)‖ := by ring
  have hBound :
      ‖method.iterate (κ i) + α i • method.searchDirection (κ i) - xStar‖ ≤
        (C + 1) * ‖method.searchDirection (κ i)‖ := by
    calc
      ‖method.iterate (κ i) + α i • method.searchDirection (κ i) - xStar‖ =
          ‖xErr i + α i • method.searchDirection (κ i)‖ := by
            simp [xErr, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ ≤ ‖xErr i‖ + ‖α i • method.searchDirection (κ i)‖ := norm_add_le _ _
      _ ≤ C * ‖method.searchDirection (κ i)‖ + ‖method.searchDirection (κ i)‖ := by
            gcongr
      _ = (C + 1) * ‖method.searchDirection (κ i)‖ := by ring
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg (show (0 : ℝ) ≤ C + 1 by positivity) (norm_nonneg _))] using hBound

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the equality-constraint vector has Fréchet derivative
`A(xStar)ᵀ` at `xStar`, in the concrete matrix spelling used in this file. -/
private lemma constraintVector_hasFDerivAt_constraintGradientAdjoint_local
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point n)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    HasFDerivAt
      problem.constraintVector
      (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
      xStar := by
  let coordDeriv : Point n →L[ℝ] (Fin m → ℝ) :=
    ContinuousLinearMap.pi fun i : Fin m ↦ fderiv ℝ (problem.constraint i) xStar
  have hCoord :
      HasFDerivAt (fun y : Point n ↦ fun i : Fin m ↦ problem.constraint i y) coordDeriv xStar := by
    -- Differentiate the packaged coordinate family constraint-by-constraint.
    rw [hasFDerivAt_pi]
    intro i
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
      exact ((hConstraintC2Local i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) xStar =
          InnerProductSpace.toDual ℝ (Point n) (gradient (problem.constraint i) xStar) := by
      simpa using hGrad.hasFDerivAt.fderiv
    exact hGrad.hasFDerivAt.congr_fderiv hFDeriv.symm
  have hToLp :
      HasFDerivAt
        (WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m)
        (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap
        (fun i : Fin m ↦ problem.constraint i xStar) :=
    PiLp.hasFDerivAt_toLp 2 (fun i : Fin m ↦ problem.constraint i xStar)
  have hComp :
      HasFDerivAt
        problem.constraintVector
        ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv)
        xStar := by
    -- Compose the coordinate derivative with the canonical `WithLp.toLp` packaging once.
    change HasFDerivAt
      (((WithLp.toLp 2 : (Fin m → ℝ) → LagrangeNewtonMultiplier m) ∘
          fun y : Point n ↦ fun i : Fin m ↦ problem.constraint i y))
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
        coordDeriv)
      xStar
    simpa [Function.comp] using hToLp.comp xStar hCoord
  have hDerivEq :
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
          coordDeriv) =
        (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint) := by
    -- Rewrite the packaged derivative coordinatewise through the adjoint Jacobian action.
    ext p i
    have hAdjointMatrix :
        Matrix.toEuclideanLin ((problem.constraintGradientMatrix xStar).transpose) =
          (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).adjoint := by
      simpa using
        (Matrix.toEuclideanLin_conjTranspose_eq_adjoint
          (problem.constraintGradientMatrix xStar))
    have hGrad :
        HasGradientAt (problem.constraint i) (gradient (problem.constraint i) xStar) xStar := by
      exact ((hConstraintC2Local i).contDiffAt.differentiableAt (by norm_num)).hasGradientAt
    have hFDeriv :
        fderiv ℝ (problem.constraint i) xStar =
          InnerProductSpace.toDual ℝ (Point n) (gradient (problem.constraint i) xStar) := by
      simpa using hGrad.hasFDerivAt.fderiv
    calc
      (((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin m ↦ ℝ)).symm.toContinuousLinearMap.comp
            coordDeriv) p) i
          = (fderiv ℝ (problem.constraint i) xStar) p := by
              simp [coordDeriv]
      _ = inner ℝ (gradient (problem.constraint i) xStar) p := by
            rw [hFDeriv, InnerProductSpace.toDual_apply_apply]
      _ = dotProduct ((gradient (problem.constraint i) xStar).ofLp) p.ofLp := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [star_trivial]
            rw [dotProduct_comm]
      _ =
          ((((Matrix.toEuclideanLin
                (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint p) i) := by
            calc
              dotProduct ((gradient (problem.constraint i) xStar).ofLp) p.ofLp
                  =
                    ((((problem.constraintGradientMatrix xStar).transpose).mulVec p.ofLp) i) := by
                      simp only [EqualityConstrainedProblem.constraintGradientMatrix_apply,
                        Matrix.mulVec, dotProduct, Matrix.transpose_apply]
              _ =
                  ((Matrix.toEuclideanLin
                      ((problem.constraintGradientMatrix xStar).transpose) p) i) := by
                        rw [Matrix.toLpLin_apply]
              _ =
                  (((Matrix.toEuclideanLin
                      (problem.constraintGradientMatrix xStar)).adjoint p) i) := by
                        rw [← hAdjointMatrix]
              _ =
                  ((((Matrix.toEuclideanLin
                        (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint
                      p) i) := by
                        rw [← LinearMap.adjoint_toContinuousLinearMap
                          (Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar))]
                        rfl
  exact hComp.congr_fderiv hDerivEq

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the endpoint equality-constraint residual on the shifted
full-step tail is already little-`o(‖d_i‖)`. -/
private lemma shiftedEndpointConstraintResidual_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    (fun i : ℕ ↦
      ‖problem.constraintVector
          (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))‖) =o[atTop]
      (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖) := by
  let xTrial : ℕ → Point n := fun i : ℕ ↦
    method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1))
  let dSeq : ℕ → Point n := fun i : ℕ ↦ method.searchDirection (κ (i + 1))
  let trialErr : ℕ → Point n := fun i : ℕ ↦ xTrial i - xStar
  let Astar : Point n →L[ℝ] LagrangeNewtonMultiplier m :=
    (((Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar)).toContinuousLinearMap).adjoint)
  have hObjectiveC1Local : ContDiff ℝ 1 problem.objective := hObjectiveC2Local.of_le (by norm_num)
  have hConstraintC1Local : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i) := fun i ↦
    (hConstraintC2Local i).of_le (by norm_num)
  rcases
      actualTailData_of_sourceTrialLittleO
        problem
        method
        hObjectiveC1Local
        hConstraintC1Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hActualIterateTail, hActualDirectionTail, hActualTrialTail, _hSigmaTail⟩
  have hShiftIterateTail :
      Tendsto (fun i : ℕ ↦ method.iterate (κ (i + 1))) atTop (nhds xStar) := by
    -- Shift the actual iterate tail once so the remaining asymptotics live on `i ↦ κ(i + 1)`.
    exact hActualIterateTail.comp (Filter.tendsto_add_atTop_nat 1)
  have hShiftDirectionTail :
      Tendsto (fun i : ℕ ↦ method.searchDirection (κ (i + 1))) atTop (nhds (0 : Point n)) := by
    -- The shifted search directions still converge to `0`.
    exact hActualDirectionTail.comp (Filter.tendsto_add_atTop_nat 1)
  have hShiftTrialTail :
      Tendsto xTrial atTop (nhds xStar) := by
    -- The shifted full-step endpoints still converge to the common limit point `xStar`.
    convert hActualTrialTail.comp (Filter.tendsto_add_atTop_nat 1) using 1
    funext i
    simp [xTrial, Function.comp]
  have hTrialSmall :
      (fun i : ℕ ↦ ‖trialErr i‖) =o[atTop] (fun i : ℕ ↦ ‖dSeq i‖) := by
    -- The source trial-point hypothesis already puts the shifted endpoint error on the step
    -- scale.
    simpa [trialErr, dSeq, xTrial] using
      (shiftedTailScaleBridge_of_sourceTrialLittleO
        problem
        method
        (xStar := xStar)
        κ
        hκLocal
        hNoTermination
        htrial).2
  have hκShiftPos : ∀ i : ℕ, 1 ≤ κ (i + 1) := by
    intro i
    have hPosLt : 0 < κ (i + 1) := lt_of_le_of_lt (Nat.zero_le _) (hκLocal (Nat.zero_lt_succ i))
    exact Nat.succ_le_of_lt hPosLt
  have hFeasibleAtLimit : problem.constraintVector xStar = 0 := by
    -- The active full-step tail still converges into the equality-feasible limit set.
    exact
      limitConstraintVector_eq_zero_of_trialTail
        problem
        method
        hConstraintC1Local
        (κ := fun i : ℕ ↦ κ (i + 1))
        hκShiftPos
        hShiftIterateTail
        hShiftDirectionTail
  have hConstraintDeriv :
      HasFDerivAt problem.constraintVector Astar xStar :=
    constraintVector_hasFDerivAt_constraintGradientAdjoint_local
      problem
      xStar
      hConstraintC2Local
  have hRemainderNhds :
      (fun y : Point n ↦ problem.constraintVector y - Astar (y - xStar)) =o[nhds xStar]
        fun y : Point n ↦ y - xStar := by
    -- Use the Fréchet derivative remainder once at `xStar`, after collapsing the base
    -- constraint vector by feasibility.
    simpa [Astar, hFeasibleAtLimit] using hConstraintDeriv.isLittleO
  have hRemainderAtTop :
      (fun i : ℕ ↦ problem.constraintVector (xTrial i) - Astar (trialErr i)) =o[atTop]
        fun i : ℕ ↦ trialErr i := by
    -- Reindex the local Taylor remainder along the shifted full-step endpoint tail.
    refine (hRemainderNhds.comp_tendsto hShiftTrialTail).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun i ↦ rfl
    · exact Filter.Eventually.of_forall fun i ↦ rfl
  have hRemainderNorm :
      (fun i : ℕ ↦ ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖) =o[atTop]
        fun i : ℕ ↦ ‖trialErr i‖ := by
    -- Move the vector remainder estimate to the scalar norm surface used by `=o`.
    exact hRemainderAtTop.norm_left.norm_right
  have hLinearBigO :
      (fun i : ℕ ↦ ‖Astar (trialErr i)‖) =O[atTop] fun i : ℕ ↦ ‖trialErr i‖ := by
    -- One operator-norm bound controls the fixed linearization map on the whole shifted tail.
    refine Asymptotics.IsBigO.of_bound ‖Astar‖ ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using
      Astar.le_opNorm (trialErr i)
  have hLinearLittle :
      (fun i : ℕ ↦ ‖Astar (trialErr i)‖) =o[atTop] fun i : ℕ ↦ ‖dSeq i‖ := by
    -- The endpoint error is itself little-`o(‖d_i‖)`, so the fixed linearization term is as
    -- well.
    exact hLinearBigO.trans_isLittleO hTrialSmall
  have hRemainderLittle :
      (fun i : ℕ ↦ ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖) =o[atTop]
        fun i : ℕ ↦ ‖dSeq i‖ := by
    -- Spend the same endpoint-error scale on the Taylor remainder.
    exact hRemainderNorm.trans_isBigO hTrialSmall.isBigO
  have hSumLittle :
      (fun i : ℕ ↦
        ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖ + ‖Astar (trialErr i)‖) =o[atTop]
        fun i : ℕ ↦ ‖dSeq i‖ :=
    hRemainderLittle.add hLinearLittle
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hBound :
      ∀ᶠ i : ℕ in atTop,
        ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖ + ‖Astar (trialErr i)‖ ≤
          ε * ‖dSeq i‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
      abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _))] using hSumLittle.bound hε
  filter_upwards [hBound] with i hi
  have hTriangle :
      ‖problem.constraintVector (xTrial i)‖ ≤
        ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖ + ‖Astar (trialErr i)‖ := by
    -- Recover the endpoint residual as the sum of its Taylor remainder and fixed linearization.
    calc
      ‖problem.constraintVector (xTrial i)‖
          = ‖(problem.constraintVector (xTrial i) - Astar (trialErr i)) + Astar (trialErr i)‖ := by
              simp [trialErr]
      _ ≤ ‖problem.constraintVector (xTrial i) - Astar (trialErr i)‖ + ‖Astar (trialErr i)‖ := by
            exact norm_add_le _ _
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
    abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _))] using le_trans hTriangle hi

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the endpoint quadratic-penalty branch exposed by the
full-step endpoint decomposition is already little-`o(‖d_i‖²)` on the shifted tail. -/
private lemma shiftedEndpointConstraintResidualSq_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    (fun i : ℕ ↦
      (((1 / 2 : ℝ) * method.initialSigma) *
        ‖problem.constraintVector
            (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))‖ ^ (2 : ℕ))) =o[atTop]
      (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ)) := by
  let residual : ℕ → ℝ := fun i : ℕ ↦
    ‖problem.constraintVector
        (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))‖
  let stepNorm : ℕ → ℝ := fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖
  have hResidual :
      residual =o[atTop] stepNorm :=
    shiftedEndpointConstraintResidual_isLittleO
      problem
      method
      hObjectiveC2Local
      hConstraintC2Local
      hxBoundedLocal
      hdBoundedLocal
      hBBoundedLocal
      hAFullColumnRankLocal
      hδLocal
      hNullspaceCurvatureLocal
      hxstarLocal
      κ
      hκLocal
      hNoTermination
      htrial
  have hSquare :
      (fun i : ℕ ↦ residual i * residual i) =o[atTop] fun i : ℕ ↦ stepNorm i * stepNorm i := by
    -- Square the endpoint residual only after recording the first-order little-`o` estimate.
    exact hResidual.mul_isBigO hResidual.isBigO
  have hRewrite :
      (fun i : ℕ ↦ (((1 / 2 : ℝ) * method.initialSigma) * residual i ^ (2 : ℕ))) =o[atTop]
        fun i : ℕ ↦ stepNorm i * stepNorm i := by
    -- Rewrite the squared residual branch into the multiplicative normal form consumed by
    -- asymptotic multiplication lemmas.
    simpa [residual, stepNorm, pow_two] using
      hSquare.const_mul_left (((1 / 2 : ℝ) * method.initialSigma))
  simpa [stepNorm, pow_two] using hRewrite

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the shifted active tail packages the iterate, direction,
trial, fixed-`sigma`, and step-scale asymptotic data that the remaining endpoint analysis
repeatedly uses. -/
private lemma shiftedFullStepTailData
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    Tendsto (fun i : ℕ ↦ method.iterate (κ (i + 1))) atTop (nhds xStar) ∧
      Tendsto (fun i : ℕ ↦ method.searchDirection (κ (i + 1))) atTop (nhds (0 : Point n)) ∧
      Tendsto (fun i : ℕ ↦ method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))
        atTop
        (nhds xStar) ∧
      (∀ᶠ i : ℕ in atTop, method.sigma (κ (i + 1)) 0 = method.initialSigma) ∧
      ((fun i : ℕ ↦ ‖method.iterate (κ (i + 1)) - xStar‖) =O[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖)) ∧
      ((fun i : ℕ ↦
        ‖method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖)) := by
  have hObjectiveC1Local : ContDiff ℝ 1 problem.objective := hObjectiveC2Local.of_le (by norm_num)
  have hConstraintC1Local : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i) := fun i ↦
    (hConstraintC2Local i).of_le (by norm_num)
  rcases
      actualTailData_of_sourceTrialLittleO
        problem
        method
        hObjectiveC1Local
        hConstraintC1Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hActualIterateTail, hActualDirectionTail, hActualTrialTail, hSigmaTail⟩
  have hShiftIterateTail :
      Tendsto (fun i : ℕ ↦ method.iterate (κ (i + 1))) atTop (nhds xStar) :=
    hActualIterateTail.comp (Filter.tendsto_add_atTop_nat 1)
  have hShiftDirectionTail :
      Tendsto (fun i : ℕ ↦ method.searchDirection (κ (i + 1))) atTop (nhds (0 : Point n)) :=
    hActualDirectionTail.comp (Filter.tendsto_add_atTop_nat 1)
  have hShiftTrialTail :
      Tendsto
        (fun i : ℕ ↦ method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))
        atTop
        (nhds xStar) :=
    hActualTrialTail.comp (Filter.tendsto_add_atTop_nat 1)
  have hShiftSigmaTail :
      ∀ᶠ i : ℕ in atTop, method.sigma (κ (i + 1)) 0 = method.initialSigma :=
    (Filter.tendsto_add_atTop_nat 1).eventually hSigmaTail
  have hScaleBridge :=
    shiftedTailScaleBridge_of_sourceTrialLittleO
      problem
      method
      (xStar := xStar)
      κ
      hκLocal
      hNoTermination
      htrial
  exact
    ⟨hShiftIterateTail, hShiftDirectionTail, hShiftTrialTail, hShiftSigmaTail,
      hScaleBridge.1, hScaleBridge.2⟩

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the shifted active tail already makes `xStar` a KKT
point, so there is a fixed multiplier whose feasibility and stationarity residual equations are
available without reopening the endpoint algebra. -/
private lemma shiftedTailStationarityResidualWitness
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    ∃ lamStar : LagrangeNewtonMultiplier m,
      problem.constraintVector xStar = 0 ∧
        gradient problem.objective xStar -
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) lamStar = 0 := by
  have hObjectiveC1Local : ContDiff ℝ 1 problem.objective := hObjectiveC2Local.of_le (by norm_num)
  have hConstraintC1Local : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i) := fun i ↦
    (hConstraintC2Local i).of_le (by norm_num)
  rcases
      shiftedFullStepTailData
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hShiftIterateTail, _hShiftDirectionTail, _hShiftTrialTail, _hShiftSigmaTail,
      _hIterateBigO, _hTrialSmall⟩
  let φ : ℕ → ℕ := fun i : ℕ ↦ κ (i + 1) - 1
  have hφ : StrictMono φ := by
    intro a b hab
    have hκlt : κ (a + 1) < κ (b + 1) := hκLocal (Nat.succ_lt_succ hab)
    have hκpos : 0 < κ (a + 1) := by
      exact lt_of_le_of_lt (Nat.zero_le (κ 0)) (hκLocal (Nat.zero_lt_succ a))
    simpa [φ] using Nat.pred_lt_pred hκpos.ne' hκlt
  have hφSucc : ∀ i : ℕ, φ i + 1 = κ (i + 1) := by
    intro i
    have hκpos : 0 < κ (i + 1) := by
      exact lt_of_le_of_lt (Nat.zero_le _) (hκLocal (Nat.zero_lt_succ i))
    simpa [φ] using Nat.succ_pred_eq_of_pos hκpos
  have hAccum :
      method.IsAccumulationPointOfGeneratedIterates xStar := by
    -- Repackage the shifted iterate tail into the generated-subsequence predicate used by
    -- Theorem 12.7.3.
    rw [SmoothExactPenaltyMethodRunFor.isAccumulationPointOfGeneratedIterates_iff]
    refine ⟨φ, hφ, ?_, ?_⟩
    · intro i j hj1 _hjle
      -- The current item already works on a fully live tail, so every selected stage is active.
      exact hNoTermination j hj1
    · -- The generated iterates along `φ` are exactly the shifted iterates `x_(κ(i+1))`.
      simpa [hφSucc]
        using hShiftIterateTail
  rcases
      smoothExactPenalty_accumulationPoint_isKKTPoint
        problem
        method
        hObjectiveC1Local
        hConstraintC1Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hAccum with
    ⟨lamStar, hKKT⟩
  rw [EqualityConstrainedProblem.isKKTPoint_iff] at hKKT
  rcases hKKT with ⟨hFeasible, hStationary⟩
  refine ⟨lamStar, ?_, ?_⟩
  · -- Feasibility of a KKT point is exactly vanishing of the equality-constraint vector.
    ext i
    exact (problem.mem_feasibleSet_iff xStar).1 hFeasible i
  · -- Rewrite the KKT stationarity equation through the equality-only Lagrangian gradient API.
    rw [gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
      problem
      xStar
      lamStar
      hObjectiveC1Local.contDiffAt
      (fun i ↦ (hConstraintC1Local i).contDiffAt)] at hStationary
    exact hStationary

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: fixing the multiplier keeps the equality-only Lagrangian
`C²` once the objective and each constraint coordinate are `C²`. -/
private lemma localLagrangianContDiffTwo_atLambdaStar
    (problem : EqualityConstrainedProblem n m)
    (lamStar : LagrangeNewtonMultiplier m)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    ContDiff ℝ 2 (fun y : Point n ↦ problem.lagrangian y lamStar) := by
  have hConstraintSumC2 :
      ContDiff ℝ 2
        (fun y : Point n ↦ ∑ i : Fin m, lamStar i * problem.constraint i y) := by
    -- Each fixed multiplier-weighted constraint coordinate stays `C²`, so their finite sum does
    -- as well.
    refine ContDiff.sum fun i _ ↦ ?_
    exact contDiff_const.mul (hConstraintC2Local i)
  -- Assemble the objective and weighted constraint sum in the canonical Lagrangian spelling.
  simpa [EqualityConstrainedProblem.lagrangian_eq] using hObjectiveC2Local.sub hConstraintSumC2

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: for a fixed multiplier `lamStar`, the frozen Lagrangian
gradient has Fréchet derivative `hessianAt` at `xStar`. -/
private lemma localLagrangianGradient_hasFDerivAt_at_lambdaStar
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point n)
    (lamStar : LagrangeNewtonMultiplier m)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i)) :
    HasFDerivAt
      (gradient (fun y : Point n ↦ problem.lagrangian y lamStar))
      (hessianAt (fun y : Point n ↦ problem.lagrangian y lamStar) xStar)
      xStar := by
  let lagrangianAt : Point n → ℝ := fun y : Point n ↦ problem.lagrangian y lamStar
  have hLagrangianC2 : ContDiffAt ℝ 2 lagrangianAt xStar := by
    simpa [lagrangianAt] using
      (localLagrangianContDiffTwo_atLambdaStar
        problem
        lamStar
        hObjectiveC2Local
        hConstraintC2Local).contDiffAt
  have hGradC1 : ContDiffAt ℝ 1 (gradient lagrangianAt) xStar := by
    -- Rewrite the gradient through the differentiated `fderiv` field so the second derivative of
    -- the frozen Lagrangian becomes the first derivative of its gradient.
    change ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ (Point n)).symm) ∘ (fderiv ℝ lagrangianAt))
      xStar
    exact
      (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ (Point n)).symm)).contDiffAt.comp
        xStar hLagrangianC2.fderiv_right_succ
  -- Normalize the derivative owner to `hessianAt` once here so downstream Taylor remainders can
  -- stay in the fixed-Lagrangian spelling.
  simpa [toEuclideanCLM_hessianMatrixAt, hessianAt] using hGradC1.differentiableAt_one.hasFDerivAt

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once the fixed-`λ*` Lagrangian is stationary at `xStar`,
its gradient remainder along any sequence converging to `xStar` is little-`o` of the point
error. -/
private lemma fixedLamStarGradientResidual_isLittleO_along
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point n)
    (lamStar : LagrangeNewtonMultiplier m)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hStationary :
      gradient (fun y : Point n ↦ problem.lagrangian y lamStar) xStar = 0)
    (y : ℕ → Point n)
    (hy : Tendsto y atTop (nhds xStar)) :
    (fun i : ℕ ↦
      ‖gradient (fun z : Point n ↦ problem.lagrangian z lamStar) (y i) -
          hessianAt (fun z : Point n ↦ problem.lagrangian z lamStar) xStar (y i - xStar)‖) =o[atTop]
      (fun i : ℕ ↦ ‖y i - xStar‖) := by
  let lagrangianAt : Point n → ℝ := fun z : Point n ↦ problem.lagrangian z lamStar
  let WStar : Point n →L[ℝ] Point n := hessianAt lagrangianAt xStar
  have hGradientDeriv :
      HasFDerivAt (gradient lagrangianAt) WStar xStar :=
    localLagrangianGradient_hasFDerivAt_at_lambdaStar
      problem
      xStar
      lamStar
      hObjectiveC2Local
      hConstraintC2Local
  have hResidualNhds :
      (fun z : Point n ↦ gradient lagrangianAt z - gradient lagrangianAt xStar - WStar (z - xStar)) =o[nhds xStar]
        fun z : Point n ↦ z - xStar := by
    simpa [lagrangianAt, WStar, ContinuousLinearMap.map_sub] using hGradientDeriv.isLittleO
  have hResidualAtTop :
      (fun i : ℕ ↦
        gradient lagrangianAt (y i) - gradient lagrangianAt xStar - WStar (y i - xStar)) =o[atTop]
        fun i : ℕ ↦ y i - xStar := by
    -- Reindex the local gradient remainder along the convergent sequence.
    refine (hResidualNhds.comp_tendsto hy).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
    · exact Filter.Eventually.of_forall fun _ ↦ rfl
  -- KKT stationarity removes the constant term from the reindexed gradient remainder.
  simpa [lagrangianAt, WStar, hStationary] using hResidualAtTop.norm_left.norm_right

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once the fixed-`λ*` Lagrangian is stationary at `xStar`,
its one-point scalar Taylor remainder is little-`o(‖y - xStar‖²)` along any sequence converging
to `xStar`. -/
private lemma fixedLamStarValueTaylor_isLittleO_along
    (problem : EqualityConstrainedProblem n m)
    (xStar : Point n)
    (lamStar : LagrangeNewtonMultiplier m)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hStationary :
      gradient (fun y : Point n ↦ problem.lagrangian y lamStar) xStar = 0)
    (y : ℕ → Point n)
    (hy : Tendsto y atTop (nhds xStar)) :
    (fun i : ℕ ↦
      |problem.lagrangian (y i) lamStar - problem.lagrangian xStar lamStar -
          (1 / 2 : ℝ) *
            inner ℝ
              (hessianAt (fun z : Point n ↦ problem.lagrangian z lamStar) xStar (y i - xStar))
              (y i - xStar)|) =o[atTop]
      (fun i : ℕ ↦ ‖y i - xStar‖ ^ (2 : ℕ)) := by
  let lagrangianAt : Point n → ℝ := fun z : Point n ↦ problem.lagrangian z lamStar
  let WStar : Point n →L[ℝ] Point n := hessianAt lagrangianAt xStar
  have hLagrangianC2 : ContDiff ℝ 2 lagrangianAt := by
    simpa [lagrangianAt] using
      localLagrangianContDiffTwo_atLambdaStar
        problem
        lamStar
        hObjectiveC2Local
        hConstraintC2Local
  have hLagrangianC1 : ContDiff ℝ 1 lagrangianAt := hLagrangianC2.of_le (by norm_num)
  have hGradientDeriv :
      HasFDerivAt (gradient lagrangianAt) WStar xStar :=
    localLagrangianGradient_hasFDerivAt_at_lambdaStar
      problem
      xStar
      lamStar
      hObjectiveC2Local
      hConstraintC2Local
  have hResidualNhds :
      (fun z : Point n ↦ gradient lagrangianAt z - gradient lagrangianAt xStar - WStar (z - xStar)) =o[nhds xStar]
        fun z : Point n ↦ z - xStar := by
    simpa [lagrangianAt, WStar, ContinuousLinearMap.map_sub] using hGradientDeriv.isLittleO
  refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
  have hResidualEvent :
      ∀ᶠ z : Point n in nhds xStar,
        ‖gradient lagrangianAt z - gradient lagrangianAt xStar - WStar (z - xStar)‖ ≤
          ε * ‖z - xStar‖ := by
    simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _))] using
      hResidualNhds.bound hε
  rcases Metric.mem_nhds_iff.mp hResidualEvent with ⟨δ, hδ_pos, hδball⟩
  have hyBall :
      ∀ᶠ i : ℕ in atTop, y i ∈ Metric.ball xStar δ := by
    exact hy.eventually (Metric.ball_mem_nhds xStar hδ_pos)
  filter_upwards [hyBall] with i hiBall
  let p : Point n := y i - xStar
  have hpNorm : ‖p‖ < δ := by
    simpa [p, Metric.mem_ball, dist_eq_norm] using hiBall
  let ray : ℝ → ℝ := fun t : ℝ ↦
    lagrangianAt (xStar + t • p) - lagrangianAt xStar -
      (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ (WStar p) p
  have hRayDeriv :
      ∀ s ∈ Set.Icc (0 : ℝ) 1,
        HasDerivWithinAt ray
          ((fderiv ℝ lagrangianAt (xStar + s • p)) p - inner ℝ (s • WStar p) p)
          (Set.Icc (0 : ℝ) 1)
          s := by
    intro s hs
    have hLag :
        HasDerivAt
          (fun t : ℝ ↦ lagrangianAt (xStar + t • p))
          ((fderiv ℝ lagrangianAt (xStar + s • p)) p)
          s := by
      -- Differentiate the frozen Lagrangian along the ray from `xStar` through `p`.
      simpa [lagrangianAt] using
        affineLine_hasDerivAt_of_contDiff (f := lagrangianAt) hLagrangianC1 xStar p s
    have hHalfSquare :
        HasDerivAt
          (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (2 : ℕ))
          s
          s := by
      have hMul :
          HasDerivAt (fun t : ℝ ↦ t * t) (1 * s + s * 1) s :=
        (hasDerivAt_id s).mul (hasDerivAt_id s)
      have hRaw :
          HasDerivAt
            (fun t : ℝ ↦ (1 / 2 : ℝ) * (t * t))
            ((1 / 2 : ℝ) * (1 * s + s * 1))
            s :=
        hMul.const_mul (1 / 2 : ℝ)
      convert hRaw using 1
      · funext t
        ring
      · ring
    have hQuad :
        HasDerivAt
          (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ (WStar p) p)
          (inner ℝ (s • WStar p) p)
          s := by
      -- The quadratic model differentiates to the Hessian action evaluated along the same ray.
      have hQuadRaw :
          HasDerivAt
            (fun t : ℝ ↦ ((1 / 2 : ℝ) * t ^ (2 : ℕ)) * inner ℝ (WStar p) p)
            (s * inner ℝ (WStar p) p)
            s := by
        simpa using hHalfSquare.mul_const (inner ℝ (WStar p) p)
      simpa [pow_two, inner_smul_left, mul_assoc, mul_left_comm, mul_comm] using hQuadRaw
    have hRayDerivRaw0 :
        HasDerivWithinAt
          (fun t : ℝ ↦
            lagrangianAt (xStar + t • p) - lagrangianAt xStar -
              (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ (WStar p) p)
          (((fderiv ℝ lagrangianAt (xStar + s • p)) p - 0) - inner ℝ (s • WStar p) p)
          (Set.Icc (0 : ℝ) 1)
          s :=
      ((hLag.sub (hasDerivAt_const s (lagrangianAt xStar))).sub hQuad).hasDerivWithinAt
    have hRayDerivRaw :
        HasDerivWithinAt
          (fun t : ℝ ↦
            lagrangianAt (xStar + t • p) - lagrangianAt xStar -
              (1 / 2 : ℝ) * t ^ (2 : ℕ) * inner ℝ (WStar p) p)
          ((fderiv ℝ lagrangianAt (xStar + s • p)) p - inner ℝ (s • WStar p) p)
          (Set.Icc (0 : ℝ) 1)
          s := by
      convert hRayDerivRaw0 using 1
      ring
    simpa [ray] using hRayDerivRaw
  have hRayBound :
      ∀ s ∈ Set.Ico (0 : ℝ) 1,
        ‖(fderiv ℝ lagrangianAt (xStar + s • p)) p - inner ℝ (s • WStar p) p‖ ≤
          ε * ‖p‖ ^ (2 : ℕ) := by
    intro s hs
    have hsIcc : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
    have hsPoint :
        xStar + s • p ∈ Metric.ball xStar δ := by
      have hsNorm :
          ‖xStar + s • p - xStar‖ < δ := by
        calc
          ‖xStar + s • p - xStar‖ = ‖s • p‖ := by simp
          _ = |s| * ‖p‖ := norm_smul _ _
          _ ≤ 1 * ‖p‖ := by
                gcongr
                have hsAbs : |s| ≤ 1 := by
                  rw [abs_of_nonneg hs.1]
                  exact hs.2.le
                exact hsAbs
          _ = ‖p‖ := by ring
          _ < δ := hpNorm
      simpa [Metric.mem_ball, dist_eq_norm] using hsNorm
    have hResidualPoint :
        ‖gradient lagrangianAt (xStar + s • p) - gradient lagrangianAt xStar -
            WStar ((xStar + s • p) - xStar)‖ ≤
          ε * ‖(xStar + s • p) - xStar‖ := by
      exact hδball hsPoint
    have hResidualRay :
        ‖gradient lagrangianAt (xStar + s • p) - WStar (s • p)‖ ≤ ε * ‖s • p‖ := by
      rw [hStationary] at hResidualPoint
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using hResidualPoint
    calc
      ‖(fderiv ℝ lagrangianAt (xStar + s • p)) p - inner ℝ (s • WStar p) p‖ =
          ‖inner ℝ (gradient lagrangianAt (xStar + s • p) - s • WStar p) p‖ := by
            have hGradEval :
                (fderiv ℝ lagrangianAt (xStar + s • p)) p =
                  inner ℝ (gradient lagrangianAt (xStar + s • p)) p :=
              (inner_gradient_left (f := lagrangianAt) (x := xStar + s • p) (y := p)).symm
            rw [hGradEval]
            rw [inner_sub_left]
      _ ≤ ‖gradient lagrangianAt (xStar + s • p) - s • WStar p‖ * ‖p‖ := by
            exact norm_inner_le_norm _ _
      _ ≤ (ε * ‖s • p‖) * ‖p‖ := by
            gcongr
            simpa [ContinuousLinearMap.map_smul] using hResidualRay
      _ ≤ (ε * ‖p‖) * ‖p‖ := by
            gcongr
            calc
              ‖s • p‖ = |s| * ‖p‖ := norm_smul _ _
              _ ≤ 1 * ‖p‖ := by
                    gcongr
                    have hsAbs : |s| ≤ 1 := by
                      rw [abs_of_nonneg hs.1]
                      exact hs.2.le
                    exact hsAbs
              _ = ‖p‖ := by ring
      _ = ε * ‖p‖ ^ (2 : ℕ) := by rw [pow_two]; ring
  have hIncrement :
      ‖ray 1 - ray 0‖ ≤ ε * ‖p‖ ^ (2 : ℕ) := by
    -- Freeze the local derivative bound on `[0,1]` and apply the one-variable MVT.
    exact norm_image_sub_le_of_norm_deriv_le_segment_01' hRayDeriv hRayBound
  -- Evaluate the ray endpoints to recover the scalar Taylor remainder at `y i = xStar + p`.
  simpa [Real.norm_eq_abs, lagrangianAt, WStar, ray, p, hStationary] using hIncrement

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the frozen half-step defect splits into the trial/base
Taylor remainders, the base gradient remainder, and one explicit Hessian cross term. -/
private lemma stationaryHalfStepDefect_eq_valueRemainders
    {f : Point n → ℝ}
    (xStar x d : Point n)
    (WStar : Point n →L[ℝ] Point n) :
    let baseErr := x - xStar
    let trialErr := x + d - xStar
    ((f (x + d) - f x) - (1 / 2 : ℝ) * inner ℝ (gradient f x) d) =
      ((f (x + d) - f xStar) -
          (1 / 2 : ℝ) * inner ℝ (WStar trialErr) trialErr) -
        ((f x - f xStar) -
          (1 / 2 : ℝ) * inner ℝ (WStar baseErr) baseErr) -
        (1 / 2 : ℝ) * inner ℝ (gradient f x - WStar baseErr) d +
        (1 / 2 : ℝ) * inner ℝ (WStar d) trialErr := by
  let baseErr : Point n := x - xStar
  let trialErr : Point n := x + d - xStar
  have hTrialErr : trialErr = baseErr + d := by
    -- Rewrite the shifted trial error as the base error plus the current step once.
    simp [trialErr, baseErr, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  -- Expand the frozen quadratic model around `xStar` and collect the four scalar pieces.
  simp [baseErr, trialErr, hTrialErr, sub_eq_add_neg, ContinuousLinearMap.map_add,
    inner_add_left, inner_add_right, mul_add]
  ring

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: the fixed-`λ*` frozen-Lagrangian half-step defect on the
shifted active tail is little-`o(‖d_i‖²)`. -/
private lemma stationaryFrozenLagrangianHalfStepDefect_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖))
    (lamStar : LagrangeNewtonMultiplier m)
    (hStationaryStar :
      gradient (fun y : Point n ↦ problem.lagrangian y lamStar) xStar = 0) :
    ((fun i : ℕ ↦
      ((problem.lagrangian
            (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))
            lamStar -
          problem.lagrangian (method.iterate (κ (i + 1))) lamStar) -
        (1 / 2 : ℝ) *
          inner ℝ
            (gradient (fun y : Point n ↦ problem.lagrangian y lamStar)
              (method.iterate (κ (i + 1))))
            (method.searchDirection (κ (i + 1))))) =o[atTop]
      (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ))) := by
  let lagrangianAt : Point n → ℝ := fun y : Point n ↦ problem.lagrangian y lamStar
  let WStar : Point n →L[ℝ] Point n := hessianAt lagrangianAt xStar
  let xSeq : ℕ → Point n := fun i : ℕ ↦ method.iterate (κ (i + 1))
  let dSeq : ℕ → Point n := fun i : ℕ ↦ method.searchDirection (κ (i + 1))
  let trialSeq : ℕ → Point n := fun i : ℕ ↦ xSeq i + dSeq i
  let stepNorm : ℕ → ℝ := fun i : ℕ ↦ ‖dSeq i‖
  let baseErr : ℕ → Point n := fun i : ℕ ↦ xSeq i - xStar
  let trialErr : ℕ → Point n := fun i : ℕ ↦ trialSeq i - xStar
  let baseValueResidual : ℕ → ℝ := fun i : ℕ ↦
    (lagrangianAt (xSeq i) - lagrangianAt xStar) -
      (1 / 2 : ℝ) * inner ℝ (WStar (baseErr i)) (baseErr i)
  let trialValueResidual : ℕ → ℝ := fun i : ℕ ↦
    (lagrangianAt (trialSeq i) - lagrangianAt xStar) -
      (1 / 2 : ℝ) * inner ℝ (WStar (trialErr i)) (trialErr i)
  let gradientResidual : ℕ → Point n := fun i : ℕ ↦
    gradient lagrangianAt (xSeq i) - WStar (baseErr i)
  let crossTerm : ℕ → ℝ := fun i : ℕ ↦
    (1 / 2 : ℝ) * inner ℝ (WStar (dSeq i)) (trialErr i)
  rcases
      shiftedFullStepTailData
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hShiftIterateTail, _hShiftDirectionTail, hShiftTrialTail, _hShiftSigmaTail, hIterateBigO,
      hTrialSmall⟩
  have hBaseValueRaw :
      baseValueResidual =o[atTop] (fun i : ℕ ↦ ‖baseErr i‖ ^ (2 : ℕ)) := by
    -- Rewrite the base-point Taylor remainder through the fixed-`λ*` scalar expansion.
    simpa [baseValueResidual, lagrangianAt, WStar, xSeq, baseErr, Real.norm_eq_abs] using
      fixedLamStarValueTaylor_isLittleO_along
        problem
        xStar
        lamStar
        hObjectiveC2Local
        hConstraintC2Local
        hStationaryStar
        xSeq
        hShiftIterateTail
  have hBaseSquareBigO :
      (fun i : ℕ ↦ ‖baseErr i‖ ^ (2 : ℕ)) =O[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    -- The shifted iterate error is already `O(‖d_i‖)`, so its square lives on the step-square
    -- scale.
    simpa [baseErr, stepNorm, xSeq, dSeq, pow_two] using hIterateBigO.mul hIterateBigO
  have hBaseValue :
      baseValueResidual =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    exact hBaseValueRaw.trans_isBigO hBaseSquareBigO
  have hTrialValueRaw :
      trialValueResidual =o[atTop] (fun i : ℕ ↦ ‖trialErr i‖ ^ (2 : ℕ)) := by
    -- The same scalar Taylor expansion applies on the shifted trial endpoints.
    simpa [trialValueResidual, lagrangianAt, WStar, trialSeq, trialErr, Real.norm_eq_abs] using
      fixedLamStarValueTaylor_isLittleO_along
        problem
        xStar
        lamStar
        hObjectiveC2Local
        hConstraintC2Local
        hStationaryStar
        trialSeq
        hShiftTrialTail
  have hTrialSquare :
      (fun i : ℕ ↦ ‖trialErr i‖ ^ (2 : ℕ)) =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    -- The shifted full-step endpoint error is already little-`o(‖d_i‖)`, so squaring it gives a
    -- little-`o(‖d_i‖²)` contribution.
    simpa [trialErr, trialSeq, stepNorm, dSeq, pow_two, mul_comm, mul_left_comm, mul_assoc] using
      hTrialSmall.mul_isBigO hTrialSmall.isBigO
  have hTrialValue :
      trialValueResidual =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    exact hTrialValueRaw.trans_isBigO hTrialSquare.isBigO
  have hGradientResidualRaw :
      (fun i : ℕ ↦ ‖gradientResidual i‖) =o[atTop] fun i : ℕ ↦ ‖baseErr i‖ := by
    -- Linearize the frozen Lagrangian gradient once at `xStar`.
    simpa [gradientResidual, lagrangianAt, WStar, xSeq, baseErr] using
      fixedLamStarGradientResidual_isLittleO_along
        problem
        xStar
        lamStar
        hObjectiveC2Local
        hConstraintC2Local
        hStationaryStar
        xSeq
        hShiftIterateTail
  have hGradientResidual :
      (fun i : ℕ ↦ ‖gradientResidual i‖) =o[atTop] stepNorm := by
    exact hGradientResidualRaw.trans_isBigO hIterateBigO
  have hGradInnerProd :
      (fun i : ℕ ↦ (1 / 2 : ℝ) * (‖gradientResidual i‖ * ‖dSeq i‖)) =o[atTop]
        (fun i : ℕ ↦ stepNorm i ^ (2 : ℕ)) := by
    -- Pair the base-point gradient remainder with the current step on the `‖d_i‖²` scale.
    simpa [stepNorm, dSeq, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (hGradientResidual.mul_isBigO (Asymptotics.isBigO_refl stepNorm atTop)).const_mul_left
        (1 / 2 : ℝ)
  have hGradientPairing :
      (fun i : ℕ ↦ (1 / 2 : ℝ) * inner ℝ (gradientResidual i) (dSeq i)) =o[atTop]
        (fun i : ℕ ↦ stepNorm i ^ (2 : ℕ)) := by
    -- Bound the scalar pairing by the product of the two norms recorded above.
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hBound := hGradInnerProd.bound hε
    filter_upwards [hBound] with i hi
    have hLeftNonneg :
        0 ≤ (1 / 2 : ℝ) * (‖gradientResidual i‖ * ‖dSeq i‖) := by
      positivity
    have hi' :
        (1 / 2 : ℝ) * (‖gradientResidual i‖ * ‖dSeq i‖) ≤
          ε * ‖stepNorm i ^ (2 : ℕ)‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hLeftNonneg] using hi
    have hInner :
        ‖(1 / 2 : ℝ) * inner ℝ (gradientResidual i) (dSeq i)‖ ≤
          (1 / 2 : ℝ) * (‖gradientResidual i‖ * ‖dSeq i‖) := by
      calc
        ‖(1 / 2 : ℝ) * inner ℝ (gradientResidual i) (dSeq i)‖ =
            (1 / 2 : ℝ) * ‖inner ℝ (gradientResidual i) (dSeq i)‖ := by
              rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖gradientResidual i‖ * ‖dSeq i‖) := by
              gcongr
              exact norm_inner_le_norm _ _
    exact le_trans hInner hi'
  have hWTrialBigO :
      (fun i : ℕ ↦ ‖WStar (trialErr i)‖) =O[atTop] fun i : ℕ ↦ ‖trialErr i‖ := by
    -- One fixed operator norm controls the Hessian action on the whole shifted trial tail.
    refine Asymptotics.IsBigO.of_bound ‖WStar‖ ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using WStar.le_opNorm (trialErr i)
  have hWTrialLittle :
      (fun i : ℕ ↦ ‖WStar (trialErr i)‖) =o[atTop] stepNorm := by
    exact hWTrialBigO.trans_isLittleO hTrialSmall
  have hWStepBigO :
      (fun i : ℕ ↦ ‖WStar (dSeq i)‖) =O[atTop] stepNorm := by
    -- The same operator norm bounds the frozen Hessian action on the search direction itself.
    refine Asymptotics.IsBigO.of_bound ‖WStar‖ ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    simpa [stepNorm, dSeq, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using WStar.le_opNorm (dSeq i)
  have hCrossProd :
      (fun i : ℕ ↦ (1 / 2 : ℝ) * (‖WStar (dSeq i)‖ * ‖trialErr i‖)) =o[atTop]
        (fun i : ℕ ↦ stepNorm i ^ (2 : ℕ)) := by
    -- Spend one `O(‖d_i‖)` factor on `WStar d_i` and one `o(‖d_i‖)` factor on the trial error.
    simpa [trialErr, stepNorm, dSeq, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      (hTrialSmall.mul_isBigO hWStepBigO).const_mul_left (1 / 2 : ℝ)
  have hCrossTerm :
      crossTerm =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    -- Bound the explicit Hessian cross term by the same product of norms.
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hBound := hCrossProd.bound hε
    filter_upwards [hBound] with i hi
    have hLeftNonneg :
        0 ≤ (1 / 2 : ℝ) * (‖WStar (dSeq i)‖ * ‖trialErr i‖) := by
      positivity
    have hi' :
        (1 / 2 : ℝ) * (‖WStar (dSeq i)‖ * ‖trialErr i‖) ≤
          ε * ‖stepNorm i ^ (2 : ℕ)‖ := by
      simpa [Real.norm_eq_abs, abs_of_nonneg hLeftNonneg] using hi
    have hInner :
        ‖crossTerm i‖ ≤ (1 / 2 : ℝ) * (‖WStar (dSeq i)‖ * ‖trialErr i‖) := by
      calc
        ‖crossTerm i‖ =
            ‖(1 / 2 : ℝ) * inner ℝ (WStar (dSeq i)) (trialErr i)‖ := by
              simp [crossTerm]
        _ = (1 / 2 : ℝ) * ‖inner ℝ (WStar (dSeq i)) (trialErr i)‖ := by
              rw [norm_mul, Real.norm_of_nonneg (by norm_num)]
        _ ≤ (1 / 2 : ℝ) * (‖WStar (dSeq i)‖ * ‖trialErr i‖) := by
              gcongr
              exact norm_inner_le_norm _ _
    exact le_trans hInner hi'
  have hDefectEq :
      (fun i : ℕ ↦
        ((problem.lagrangian (trialSeq i) lamStar - problem.lagrangian (xSeq i) lamStar) -
          (1 / 2 : ℝ) * inner ℝ (gradient lagrangianAt (xSeq i)) (dSeq i))) =
      (fun i : ℕ ↦
        trialValueResidual i - baseValueResidual i -
          (1 / 2 : ℝ) * inner ℝ (gradientResidual i) (dSeq i) +
          crossTerm i) := by
    funext i
    -- Rewrite the half-step defect once through the frozen quadratic model at `xStar`.
    simpa [lagrangianAt, WStar, xSeq, dSeq, trialSeq, baseErr, trialErr, baseValueResidual,
      trialValueResidual, gradientResidual, crossTerm] using
      stationaryHalfStepDefect_eq_valueRemainders
        (f := lagrangianAt)
        xStar
        (xSeq i)
        (dSeq i)
        WStar
  have hAsymptotic :
      (fun i : ℕ ↦
        trialValueResidual i - baseValueResidual i -
          (1 / 2 : ℝ) * inner ℝ (gradientResidual i) (dSeq i) +
          crossTerm i) =o[atTop]
      (fun i : ℕ ↦ stepNorm i ^ (2 : ℕ)) :=
    (hTrialValue.sub hBaseValue).sub hGradientPairing |>.add hCrossTerm
  -- Consume the exact stationary decomposition and keep the final theorem on the step-square
  -- scale only.
  exact hAsymptotic.congr'
    (Filter.Eventually.of_forall fun i ↦ by
      simpa using congrArg (fun f : ℕ → ℝ ↦ f i) hDefectEq.symm)
    (Filter.Eventually.of_forall fun i ↦ rfl)

omit problem method κ hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar hκ in

/-- Helper for Chapter12 Lemma 12.7.4: along the shifted active tail, the raw endpoint defect
`(Φ(1) - Φ(0)) - (1/2) Φ'(0)` is little-`o(‖d‖²)`. This isolates the only remaining analytic
estimate from the final Step-3 sufficient-decrease arithmetic. -/
private lemma shiftedFullStepEndpointDefect_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    (fun i : ℕ ↦
      (method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0) -
        (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0) =o[atTop]
      (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ)) := by
  -- Route correction: isolate the source-facing endpoint defect itself instead of mixing it
  -- with the final `μ < 1 / 2` scalar comparison.
  -- Route correction: the earlier `C²` helper idea
  -- `‖∇f (x_i + α • d_i) - ∇f x_i‖ ≤ ε * ‖d_i‖` for every `ε > 0` is false in general, so the
  -- remaining proof must use the coupled endpoint/derivative cancellation in the full-step
  -- profile rather than trying to force each gradient-difference branch to be little-`o(‖d_i‖)`
  -- separately.
  have hObjectiveC1Local : ContDiff ℝ 1 problem.objective := hObjectiveC2Local.of_le (by norm_num)
  have hConstraintC1Local : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i) := fun i ↦
    (hConstraintC2Local i).of_le (by norm_num)
  have hConstraintResidualSq :
      (fun i : ℕ ↦
        (((1 / 2 : ℝ) * method.initialSigma) *
          ‖problem.constraintVector
              (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1)))‖ ^ (2 : ℕ))) =o[atTop]
        (fun i : ℕ ↦ ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ)) :=
    shiftedEndpointConstraintResidualSq_isLittleO
      problem
      method
      hObjectiveC2Local
      hConstraintC2Local
      hxBoundedLocal
      hdBoundedLocal
      hBBoundedLocal
      hAFullColumnRankLocal
      hδLocal
      hNullspaceCurvatureLocal
      hxstarLocal
      κ
      hκLocal
      hNoTermination
      htrial
  rcases
      shiftedFullStepTailData
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hShiftIterateTail, _hShiftDirectionTail, hShiftTrialTail, hShiftSigmaTail,
      hIterateBigO, hTrialSmall⟩
  rcases method.isFor with
    ⟨pseudoinverseField, hPseudoInv, _hSubproblemObjective, hConstraintValue, hPhi,
      _hSigmaBridge, hConstraintJacobianRaw⟩
  have hConstraintJacobian :
      ∀ x : Point n, method.constraintJacobian x = problem.constraintGradientCombination x := by
    intro x
    funext lam
    exact hConstraintJacobianRaw x lam
  have hκShiftPos : ∀ i : ℕ, 1 ≤ κ (i + 1) := by
    intro i
    have hPosLt : 0 < κ (i + 1) := by
      exact lt_of_le_of_lt (Nat.zero_le _) (hκLocal (Nat.zero_lt_succ i))
    exact Nat.succ_le_of_lt hPosLt
  have hTransport :
      ∀ᶠ i : ℕ in atTop,
        let g : ℝ → ℝ := fun α : ℝ ↦
          smoothExactPenaltyTrialPath
            problem
            pseudoinverseField
            (method.iterate (κ (i + 1)))
            (method.searchDirection (κ (i + 1)))
            1
            method.initialSigma
            α
        method.phi (κ (i + 1)) 0 1 = g 1 ∧
          method.phi (κ (i + 1)) 0 0 = g 0 ∧
          HasDerivAt g (method.phiDerivAtZero (κ (i + 1)) 0) 0 := by
    filter_upwards [hShiftSigmaTail] with i hiSigma
    exact
      fullStepProfileTransportFixedField
        problem
        method
        pseudoinverseField
        hPhi
        (hκShiftPos i)
        (hNoTermination (κ (i + 1)) (hκShiftPos i))
        hiSigma
  have hShiftStageFeasible :
      ∀ᶠ i : ℕ in atTop,
        Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (method.iterate (κ (i + 1)))).transpose)
            (method.searchDirection (κ (i + 1))) =
          -problem.constraintVector (method.iterate (κ (i + 1))) := by
    filter_upwards [Filter.Eventually.of_forall fun i ↦
      (stageFeasible_iff_matrixFeasible
        problem
        method.toSmoothExactPenaltyMethod
        hConstraintJacobian
        (κ (i + 1))
        (method.searchDirection (κ (i + 1)))).1
        (searchDirection_stageFeasible method.toSmoothExactPenaltyMethod (hκShiftPos i))] with i hi
    rw [mem_equalitySmoothExactPenaltyFeasibleSet_iff] at hi
    simpa [hConstraintValue (κ (i + 1)), add_comm] using
      eq_neg_of_add_eq_zero_left hi
  have hEndpointMultiplierSmall :
      ∀ {ε : ℝ}, 0 < ε →
        ∃ K : ℕ, ∀ ⦃i : ℕ⦄, K ≤ i →
          ‖fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ (i + 1)) + method.searchDirection (κ (i + 1))) -
            fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (method.iterate (κ (i + 1)))‖ ≤ ε := by
    intro ε hε
    rcases
        fullStepEndpointMultiplierDifference_small_eventually
          problem
          method
          hObjectiveC1Local
          hConstraintC1Local
          hAFullColumnRankLocal
          pseudoinverseField
          hPseudoInv
          (κ := fun i : ℕ ↦ κ (i + 1))
          hShiftIterateTail
          hShiftTrialTail
          hε with
      ⟨K, hK⟩
    exact ⟨K, fun i hi ↦ hK hi⟩
  let xSeq : ℕ → Point n := fun i : ℕ ↦ method.iterate (κ (i + 1))
  let dSeq : ℕ → Point n := fun i : ℕ ↦ method.searchDirection (κ (i + 1))
  let gSeq : ℕ → ℝ → ℝ := fun i α ↦
    smoothExactPenaltyTrialPath
      problem
      pseudoinverseField
      (xSeq i)
      (dSeq i)
      1
      method.initialSigma
      α
  have hTransportEq :
      (fun i : ℕ ↦
        (method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0) -
          (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0) =ᶠ[atTop]
        fun i : ℕ ↦
          (gSeq i 1 - gSeq i 0) - (1 / 2 : ℝ) * deriv (gSeq i) 0 := by
    -- Transport the endpoint defect once to the fixed full-step profile `gSeq`.
    filter_upwards [hTransport] with i hi
    rcases hi with ⟨hPhiOne, hPhiZero, hDeriv⟩
    have hDerivEq : deriv (gSeq i) 0 = method.phiDerivAtZero (κ (i + 1)) 0 := by
      simpa [gSeq] using hDeriv.deriv
    simp [gSeq, xSeq, dSeq, hPhiOne, hPhiZero, hDerivEq]
  have hRewrite :
      (fun i : ℕ ↦
        (gSeq i 1 - gSeq i 0) - (1 / 2 : ℝ) * deriv (gSeq i) 0) =ᶠ[atTop]
      fun i : ℕ ↦
        ((problem.objective (xSeq i + dSeq i) -
              dotProduct
                (fletcherMultiplierEstimate1023
                  problem.objective
                  pseudoinverseField
                  (xSeq i + dSeq i))
                (problem.constraintVector (xSeq i + dSeq i)) -
              (problem.objective (xSeq i) -
                dotProduct
                  (fletcherMultiplierEstimate1023
                    problem.objective
                    pseudoinverseField
                    (xSeq i + dSeq i))
                  (problem.constraintVector (xSeq i)))) -
            (1 / 2 : ℝ) *
              (inner ℝ (gradient problem.objective (xSeq i)) (dSeq i) -
                dotProduct
                  (fletcherMultiplierEstimate1023
                    problem.objective
                    pseudoinverseField
                    (xSeq i + dSeq i))
                  (Matrix.toEuclideanLin
                    ((problem.constraintGradientMatrix (xSeq i)).transpose)
                    (dSeq i)))) +
          (((1 / 2 : ℝ) * method.initialSigma) *
            ‖problem.constraintVector (xSeq i + dSeq i)‖ ^ (2 : ℕ)) := by
    -- Rewrite the transported defect through the fixed full-step decomposition theorem.
    filter_upwards [hShiftStageFeasible] with i hi
    simpa [xSeq, dSeq, gSeq] using
      fullStepEndpointDefect_eq_coupledSecondOrderRemainder
        problem
        hObjectiveC1Local
        hConstraintC1Local
        pseudoinverseField
        (xSeq i)
        (dSeq i)
        method.initialSigma
        hi
  let frozenBranch : ℕ → ℝ := fun i : ℕ ↦
    ((problem.objective (xSeq i + dSeq i) -
          dotProduct
            (fletcherMultiplierEstimate1023
              problem.objective
              pseudoinverseField
              (xSeq i + dSeq i))
            (problem.constraintVector (xSeq i + dSeq i)) -
          (problem.objective (xSeq i) -
            dotProduct
              (fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (xSeq i + dSeq i))
              (problem.constraintVector (xSeq i)))) -
        (1 / 2 : ℝ) *
          (inner ℝ (gradient problem.objective (xSeq i)) (dSeq i) -
            dotProduct
              (fletcherMultiplierEstimate1023
                problem.objective
                pseudoinverseField
                (xSeq i + dSeq i))
              (Matrix.toEuclideanLin
                ((problem.constraintGradientMatrix (xSeq i)).transpose)
                (dSeq i))))
  let frozenLagrangianBranch : ℕ → ℝ := fun i : ℕ ↦
    ((problem.lagrangian
          (xSeq i + dSeq i)
          (fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (xSeq i + dSeq i))) -
        (problem.lagrangian
          (xSeq i)
          (fletcherMultiplierEstimate1023
            problem.objective
            pseudoinverseField
            (xSeq i + dSeq i)))) -
      (1 / 2 : ℝ) *
        inner ℝ
          (gradient
            (fun y : Point n ↦
              problem.lagrangian y
                (fletcherMultiplierEstimate1023
                  problem.objective
                  pseudoinverseField
                  (xSeq i + dSeq i)))
            (xSeq i))
          (dSeq i)
  have hFrozenBranchRewrite :
      frozenBranch = frozenLagrangianBranch := by
    funext i
    -- Rewrite the non-penalty endpoint branch once into the frozen-Lagrangian half-step defect.
    simpa [frozenBranch, frozenLagrangianBranch, xSeq, dSeq] using
      fullStepFrozenMultiplierBranch_eq_lagrangianHalfStepDefect
        problem
        hObjectiveC1Local
        hConstraintC1Local
        pseudoinverseField
        (xSeq i)
        (dSeq i)
  rcases
      shiftedTailStationarityResidualWitness
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨lamStar, hConstraintStar, hStationaryStar⟩
  let trialSeq : ℕ → Point n := fun i : ℕ ↦ xSeq i + dSeq i
  let stepNorm : ℕ → ℝ := fun i : ℕ ↦ ‖dSeq i‖
  let lagrangianAt : Point n → ℝ := fun y : Point n ↦ problem.lagrangian y lamStar
  let WStar : Point n →L[ℝ] Point n := hessianAt lagrangianAt xStar
  let lambdaTrial : ℕ → LagrangeNewtonMultiplier m := fun i : ℕ ↦
    fletcherMultiplierEstimate1023 problem.objective pseudoinverseField (trialSeq i)
  let constraintFactor : ℕ → LagrangeNewtonMultiplier m := fun i : ℕ ↦
    problem.constraintVector (trialSeq i) - (1 / 2 : ℝ) • problem.constraintVector (xSeq i)
  let stationaryBranch : ℕ → ℝ := fun i : ℕ ↦
    ((problem.lagrangian (trialSeq i) lamStar - problem.lagrangian (xSeq i) lamStar) -
      (1 / 2 : ℝ) *
        inner ℝ
          (gradient (fun y : Point n ↦ problem.lagrangian y lamStar) (xSeq i))
          (dSeq i))
  let multiplierError : ℕ → ℝ := fun i : ℕ ↦
    dotProduct (lambdaTrial i - lamStar) (constraintFactor i)
  let penaltyBranch : ℕ → ℝ := fun i : ℕ ↦
    (((1 / 2 : ℝ) * method.initialSigma) * ‖problem.constraintVector (trialSeq i)‖ ^ (2 : ℕ))
  have hFrozenStationary :
      gradient lagrangianAt xStar = 0 := by
    -- Rewrite the fixed KKT witness through the frozen-Lagrangian gradient owner once.
    simpa [lagrangianAt] using
      (gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
        problem
        xStar
        lamStar
        hObjectiveC1Local.contDiffAt
        (fun i ↦ (hConstraintC1Local i).contDiffAt)).trans hStationaryStar
  have hStationaryBranch :
      stationaryBranch =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    -- The fixed-`λ*` stationary half-step defect is already closed by the theorem-local Taylor
    -- helper, so the final theorem only consumes that stable asymptotic interface.
    simpa [stationaryBranch, trialSeq, stepNorm, lagrangianAt, xSeq, dSeq] using
      stationaryFrozenLagrangianHalfStepDefect_isLittleO
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial
        lamStar
        hFrozenStationary
  let trialErr : ℕ → Point n := fun i : ℕ ↦ trialSeq i - xStar
  let trialGradientResidual : ℕ → Point n := fun i : ℕ ↦
    gradient lagrangianAt (trialSeq i) - WStar (trialErr i)
  have hTrialGradientResidualRaw :
      (fun i : ℕ ↦ ‖trialGradientResidual i‖) =o[atTop] fun i : ℕ ↦ ‖trialErr i‖ := by
    -- Linearize the fixed-`λ*` gradient on the shifted trial endpoints once.
    simpa [trialGradientResidual, lagrangianAt, WStar, trialSeq, trialErr] using
      fixedLamStarGradientResidual_isLittleO_along
        problem
        xStar
        lamStar
        hObjectiveC2Local
        hConstraintC2Local
        hFrozenStationary
        trialSeq
        hShiftTrialTail
  have hTrialGradientResidual :
      (fun i : ℕ ↦ ‖trialGradientResidual i‖) =o[atTop] stepNorm := by
    exact hTrialGradientResidualRaw.trans_isBigO hTrialSmall.isBigO
  have hWTrialBigO :
      (fun i : ℕ ↦ ‖WStar (trialErr i)‖) =O[atTop] fun i : ℕ ↦ ‖trialErr i‖ := by
    -- One operator-norm bound controls the frozen Hessian action on the shifted trial error.
    refine Asymptotics.IsBigO.of_bound ‖WStar‖ ?_
    refine Filter.Eventually.of_forall ?_
    intro i
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _),
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using WStar.le_opNorm (trialErr i)
  have hWTrialLittle :
      (fun i : ℕ ↦ ‖WStar (trialErr i)‖) =o[atTop] stepNorm := by
    exact hWTrialBigO.trans_isLittleO hTrialSmall
  have hGradientTrialNormLittle :
      (fun i : ℕ ↦ ‖gradient lagrangianAt (trialSeq i)‖) =o[atTop] stepNorm := by
    have hSumLittle :
        (fun i : ℕ ↦ ‖trialGradientResidual i‖ + ‖WStar (trialErr i)‖) =o[atTop] stepNorm :=
      hTrialGradientResidual.add hWTrialLittle
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hBound :
        ∀ᶠ i : ℕ in atTop,
          ‖trialGradientResidual i‖ + ‖WStar (trialErr i)‖ ≤ ε * ‖stepNorm i‖ := by
      simpa [stepNorm, Real.norm_eq_abs,
        abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hε.le (norm_nonneg _))] using hSumLittle.bound hε
    filter_upwards [hBound] with i hi
    have hTriangle :
        ‖gradient lagrangianAt (trialSeq i)‖ ≤
          ‖trialGradientResidual i‖ + ‖WStar (trialErr i)‖ := by
      calc
        ‖gradient lagrangianAt (trialSeq i)‖ =
            ‖trialGradientResidual i + WStar (trialErr i)‖ := by
              simp [trialGradientResidual]
        _ ≤ ‖trialGradientResidual i‖ + ‖WStar (trialErr i)‖ := norm_add_le _ _
    simpa [stepNorm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using le_trans hTriangle hi
  let matrixToCLM :
      Matrix (Fin n) (Fin m) ℝ →ₗ[ℝ] LagrangeNewtonMultiplier m →L[ℝ] Point n :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin n) (Fin m) ℝ ≃ₗ[ℝ] (LagrangeNewtonMultiplier m →ₗ[ℝ] Point n))).trans
      LinearMap.toContinuousLinearMap
  let AField : Point n → LagrangeNewtonMultiplier m →L[ℝ] Point n := fun x ↦
    matrixToCLM (problem.constraintGradientMatrix x)
  have hMatrixToCLMCont : Continuous matrixToCLM :=
    matrixToCLM.continuous_of_finiteDimensional
  have hAFieldCont : ContinuousAt AField xStar := by
    -- The Jacobian matrix field is continuous under the global `C¹` hypotheses.
    exact
      hMatrixToCLMCont.continuousAt.comp
        (whp_constraintGradientMatrix_continuous problem hConstraintC1Local).continuousAt
  have hAstar :
      secondOrderCorrectionJacobianHasFullColumnRankAt AField xStar := by
    intro y₁ y₂ hEq
    have hEq' :
        Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) y₁ =
          Matrix.toEuclideanLin (problem.constraintGradientMatrix xStar) y₂ := by
      simpa [AField, matrixToCLM] using hEq
    exact hAFullColumnRankLocal xStar hEq'
  rcases
      eventually_uniform_jacobian_norm_lower_bound
        trialSeq
        xStar
        AField
        hShiftTrialTail
        hAFieldCont
        hAstar with
    ⟨γ, hγPos, Kγ, hγTail⟩
  have hTrialJacobianLower :
      ∀ᶠ i : ℕ in atTop,
        ∀ mu : LagrangeNewtonMultiplier m,
          γ * ‖mu‖ ≤
            ‖Matrix.toEuclideanLin (problem.constraintGradientMatrix (trialSeq i)) mu‖ := by
    rw [Filter.eventually_atTop]
    refine ⟨Kγ, ?_⟩
    intro i hi mu
    simpa [AField, matrixToCLM, trialSeq] using hγTail hi mu
  have hTrialNormalEq :
      ∀ i : ℕ,
        Matrix.toEuclideanLin
            (((problem.constraintGradientMatrix (trialSeq i)).transpose *
              problem.constraintGradientMatrix (trialSeq i)))
            (lambdaTrial i - lamStar) =
          Matrix.toEuclideanLin
            ((problem.constraintGradientMatrix (trialSeq i)).transpose)
            (gradient lagrangianAt (trialSeq i)) := by
    intro i
    have hNormal :=
      fletcherMultiplierEstimateNormalEquation
        problem
        pseudoinverseField
        hPseudoInv
        (trialSeq i)
    have hGradLag :
        gradient lagrangianAt (trialSeq i) =
          gradient problem.objective (trialSeq i) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (trialSeq i)) lamStar := by
      simpa [lagrangianAt] using
        gradientLagrangian_eq_objective_sub_constraintAction_of_contDiff
          problem
          (trialSeq i)
          lamStar
          hObjectiveC1Local.contDiffAt
          (fun j ↦ (hConstraintC1Local j).contDiffAt)
    -- Subtract the fixed-`λ*` normal-equation residual from Fletcher's trial-endpoint equation.
    calc
      Matrix.toEuclideanLin
          (((problem.constraintGradientMatrix (trialSeq i)).transpose *
            problem.constraintGradientMatrix (trialSeq i)))
          (lambdaTrial i - lamStar)
          =
        Matrix.toEuclideanLin
          (((problem.constraintGradientMatrix (trialSeq i)).transpose *
            problem.constraintGradientMatrix (trialSeq i)))
          (lambdaTrial i) -
        Matrix.toEuclideanLin
          (((problem.constraintGradientMatrix (trialSeq i)).transpose *
            problem.constraintGradientMatrix (trialSeq i)))
          lamStar := by
            simp [lambdaTrial]
      _ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix (trialSeq i)).transpose)
          (gradient problem.objective (trialSeq i)) -
        Matrix.toEuclideanLin
          (((problem.constraintGradientMatrix (trialSeq i)).transpose *
            problem.constraintGradientMatrix (trialSeq i)))
          lamStar := by
            rw [hNormal]
      _ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix (trialSeq i)).transpose)
          (gradient problem.objective (trialSeq i)) -
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix (trialSeq i)).transpose)
          (Matrix.toEuclideanLin (problem.constraintGradientMatrix (trialSeq i)) lamStar) := by
            rw [toEuclideanLin_mul_apply]
      _ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix (trialSeq i)).transpose)
          (gradient problem.objective (trialSeq i) -
            Matrix.toEuclideanLin (problem.constraintGradientMatrix (trialSeq i)) lamStar) := by
            simp
      _ =
        Matrix.toEuclideanLin
          ((problem.constraintGradientMatrix (trialSeq i)).transpose)
          (gradient lagrangianAt (trialSeq i)) := by
            rw [hGradLag]
  have hMultiplierDeviation :
      (fun i : ℕ ↦ ‖lambdaTrial i - lamStar‖) =o[atTop] stepNorm := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hGradBound :
        ∀ᶠ i : ℕ in atTop,
          ‖gradient lagrangianAt (trialSeq i)‖ ≤ (γ * ε) * stepNorm i := by
      have hγε : 0 < γ * ε := mul_pos hγPos hε
      simpa [stepNorm, mul_assoc, mul_left_comm, mul_comm] using
        hGradientTrialNormLittle.bound hγε
    filter_upwards [hTrialJacobianLower, hGradBound] with i hiLower hiGrad
    have hSolve :
        γ * ‖lambdaTrial i - lamStar‖ ≤ ‖gradient lagrangianAt (trialSeq i)‖ := by
      exact
        normalEquationSolution_norm_mul_le_of_jacobianLowerBound
          (A := problem.constraintGradientMatrix (trialSeq i))
          (g := gradient lagrangianAt (trialSeq i))
          (lam := lambdaTrial i - lamStar)
          (γ := γ)
          (hNormal := hTrialNormalEq i)
          (hLower := hiLower)
    have hScaledGrad :
        ‖gradient lagrangianAt (trialSeq i)‖ ≤ γ * (ε * stepNorm i) := by
      simpa [mul_assoc, mul_left_comm, mul_comm] using hiGrad
    have hCombined :
        γ * ‖lambdaTrial i - lamStar‖ ≤ γ * (ε * stepNorm i) :=
      le_trans hSolve hScaledGrad
    have hγ_ne : γ ≠ 0 := ne_of_gt hγPos
    have hScaled :
        γ⁻¹ * (γ * ‖lambdaTrial i - lamStar‖) ≤ γ⁻¹ * (γ * (ε * stepNorm i)) := by
      exact mul_le_mul_of_nonneg_left hCombined (inv_nonneg.mpr hγPos.le)
    have hStepNonneg : 0 ≤ stepNorm i := by
      simp [stepNorm]
    simpa [abs_of_nonneg hStepNonneg, hγ_ne, mul_assoc] using hScaled
  have hTrialConstraintResidual :
      (fun i : ℕ ↦ ‖problem.constraintVector (trialSeq i)‖) =o[atTop] stepNorm := by
    simpa [trialSeq, stepNorm, xSeq, dSeq] using
      shiftedEndpointConstraintResidual_isLittleO
        problem
        method
        hObjectiveC2Local
        hConstraintC2Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial
  let transposeMatrixToCLM :
      Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] Point n →L[ℝ] LagrangeNewtonMultiplier m :=
    ((Matrix.toEuclideanLin :
        Matrix (Fin m) (Fin n) ℝ ≃ₗ[ℝ] (Point n →ₗ[ℝ] LagrangeNewtonMultiplier m))).trans
      LinearMap.toContinuousLinearMap
  let adjointField : Point n → Point n →L[ℝ] LagrangeNewtonMultiplier m := fun x ↦
    transposeMatrixToCLM ((problem.constraintGradientMatrix x).transpose)
  have hTransposeMatrixToCLMCont : Continuous transposeMatrixToCLM :=
    transposeMatrixToCLM.continuous_of_finiteDimensional
  have hAdjointFieldTail :
      Tendsto (fun i : ℕ ↦ adjointField (xSeq i)) atTop (nhds (adjointField xStar)) := by
    -- Continuity of the transpose Jacobian field transports the shifted iterate tail.
    exact
      (hTransposeMatrixToCLMCont.continuousAt.comp
        (whp_constraintGradientMatrix_continuous problem hConstraintC1Local).matrix_transpose.continuousAt).tendsto.comp
        hShiftIterateTail
  rcases
      eventualNormBoundOfTendsto
        (fun i : ℕ ↦ adjointField (xSeq i))
        hAdjointFieldTail with
    ⟨C, _hCPos, KC, hCTail⟩
  have hAdjointNormBound :
      ∀ᶠ i : ℕ in atTop, ‖adjointField (xSeq i)‖ ≤ C := by
    rw [Filter.eventually_atTop]
    exact ⟨KC, hCTail⟩
  have hConstraintFactorBigO :
      (fun i : ℕ ↦ ‖constraintFactor i‖) =O[atTop] stepNorm := by
    refine Asymptotics.IsBigO.of_bound (1 + C / 2) ?_
    have hTrialBound :
        ∀ᶠ i : ℕ in atTop,
          ‖problem.constraintVector (trialSeq i)‖ ≤ stepNorm i := by
      simpa [trialSeq, stepNorm, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _),
        abs_of_nonneg (mul_nonneg zero_lt_one.le (norm_nonneg _))] using
        hTrialConstraintResidual.bound zero_lt_one
    filter_upwards [hTrialBound, hAdjointNormBound, hShiftStageFeasible] with i hiTrial hiNorm hiStage
    have hBaseLe :
        ‖problem.constraintVector (xSeq i)‖ ≤ C * stepNorm i := by
      have hStageEq :
          adjointField (xSeq i) (dSeq i) = -problem.constraintVector (xSeq i) := by
        simpa [adjointField, transposeMatrixToCLM, xSeq, dSeq] using hiStage
      calc
        ‖problem.constraintVector (xSeq i)‖ = ‖adjointField (xSeq i) (dSeq i)‖ := by
            rw [hStageEq, norm_neg]
        _ ≤ ‖adjointField (xSeq i)‖ * ‖dSeq i‖ := (adjointField (xSeq i)).le_opNorm (dSeq i)
        _ ≤ C * stepNorm i := by
            gcongr
    have hTriangle :
        ‖constraintFactor i‖ ≤
          ‖problem.constraintVector (trialSeq i)‖ +
            (1 / 2 : ℝ) * ‖problem.constraintVector (xSeq i)‖ := by
      calc
        ‖constraintFactor i‖ =
            ‖problem.constraintVector (trialSeq i) - (1 / 2 : ℝ) • problem.constraintVector (xSeq i)‖ := by
              simp [constraintFactor]
        _ ≤ ‖problem.constraintVector (trialSeq i)‖ +
              ‖(1 / 2 : ℝ) • problem.constraintVector (xSeq i)‖ := norm_sub_le _ _
        _ = ‖problem.constraintVector (trialSeq i)‖ +
              (1 / 2 : ℝ) * ‖problem.constraintVector (xSeq i)‖ := by
              rw [norm_smul, Real.norm_of_nonneg (by norm_num)]
    have hFinal :
        ‖constraintFactor i‖ ≤ (1 + C / 2) * stepNorm i := by
      linarith [hiTrial, hBaseLe, hTriangle]
    simpa [stepNorm, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hFinal
  have hMultiplierErrorProd :
      (fun i : ℕ ↦ ‖lambdaTrial i - lamStar‖ * ‖constraintFactor i‖) =o[atTop]
        (fun i : ℕ ↦ stepNorm i ^ (2 : ℕ)) := by
    -- The multiplier error is the product of an `o(‖d_i‖)` multiplier deviation and an
    -- `O(‖d_i‖)` constraint factor.
    simpa [stepNorm, pow_two, mul_assoc, mul_left_comm, mul_comm] using
      hMultiplierDeviation.mul_isBigO hConstraintFactorBigO
  have hMultiplierErrorLittle :
      multiplierError =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    have hBound :
        ∀ᶠ i : ℕ in atTop,
          ‖lambdaTrial i - lamStar‖ * ‖constraintFactor i‖ ≤
            ε * (stepNorm i ^ (2 : ℕ)) := by
      simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        abs_of_nonneg (mul_nonneg hε.le (sq_nonneg _))] using
        hMultiplierErrorProd.bound hε
    filter_upwards [hBound] with i hi
    have hDot :
        ‖multiplierError i‖ ≤ ‖lambdaTrial i - lamStar‖ * ‖constraintFactor i‖ := by
      calc
        ‖multiplierError i‖ =
            ‖inner ℝ (constraintFactor i) (lambdaTrial i - lamStar)‖ := by
              simp [multiplierError, dotProduct_eq_inner_right, inner_sub_right]
        _ ≤ ‖constraintFactor i‖ * ‖lambdaTrial i - lamStar‖ := by
              exact norm_inner_le_norm _ _
        _ = ‖lambdaTrial i - lamStar‖ * ‖constraintFactor i‖ := by ring
    exact le_trans hDot <| by
      simpa [stepNorm, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hε.le (sq_nonneg _))] using hi
  have hFrozenBranchEq :
      frozenBranch =ᶠ[atTop] fun i : ℕ ↦ stationaryBranch i - multiplierError i := by
    filter_upwards [hShiftStageFeasible] with i hi
    simpa [frozenBranch, stationaryBranch, multiplierError, lambdaTrial, constraintFactor,
      trialSeq, xSeq, dSeq] using
      frozenLagrangianBranch_eq_stationaryDefect_sub_multiplierError
        problem
        hObjectiveC1Local
        hConstraintC1Local
        pseudoinverseField
        (xSeq i)
        (dSeq i)
        lamStar
        hi
  have hFrozenBranchLittle :
      frozenBranch =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    exact (hStationaryBranch.sub hMultiplierErrorLittle).congr' hFrozenBranchEq.symm
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hPenaltyBranch :
      penaltyBranch =o[atTop] fun i : ℕ ↦ stepNorm i ^ (2 : ℕ) := by
    simpa [penaltyBranch, stepNorm, trialSeq, xSeq, dSeq] using hConstraintResidualSq
  have hDefectEq :
      (fun i : ℕ ↦
        (method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0) -
          (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0) =ᶠ[atTop]
      fun i : ℕ ↦ frozenBranch i + penaltyBranch i := by
    filter_upwards [hTransportEq, hRewrite] with i hiTransport hiRewrite
    exact hiTransport.trans <| by
      simpa [frozenBranch, penaltyBranch, trialSeq, xSeq, dSeq] using hiRewrite
  -- Keep the final closure in the already-stabilized transport world and add the penalty branch
  -- only after the frozen-Lagrangian endpoint defect is on the `‖d_i‖²` scale.
  exact (hFrozenBranchLittle.add hPenaltyBranch).congr' hDefectEq.symm
    (Filter.Eventually.of_forall fun _ ↦ rfl)

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: once the shifted full-step endpoint defect is bounded by
an `ε ‖d‖²` tail term, the remaining full-step acceptance argument is purely scalar. -/
private lemma eventually_fullStepEndpointUpperEstimate_shifted
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ i : ℕ in atTop,
      method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0 ≤
        (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0 +
          ε * ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ) :=
by
  have hDefect :=
    shiftedFullStepEndpointDefect_isLittleO
      (problem := problem)
      (method := method)
      (hObjectiveC2Local := hObjectiveC2Local)
      (hConstraintC2Local := hConstraintC2Local)
      (hxBoundedLocal := hxBoundedLocal)
      (hdBoundedLocal := hdBoundedLocal)
      (hBBoundedLocal := hBBoundedLocal)
      (hAFullColumnRankLocal := hAFullColumnRankLocal)
      (δ := δ)
      (hδLocal := hδLocal)
      (hNullspaceCurvatureLocal := hNullspaceCurvatureLocal)
      (xStar := xStar)
      (hxstarLocal := hxstarLocal)
      (κ := κ)
      (hκLocal := hκLocal)
      (hNoTermination := hNoTermination)
      (htrial := htrial)
  have hDefectBound :
      ∀ᶠ i : ℕ in atTop,
        |(method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0) -
            (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0| ≤
          ε * ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ) := by
    -- Convert the little-`o` defect to an eventual epsilon bound before restoring the target
    -- inequality.
    simpa [Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg hε.le (pow_nonneg (norm_nonneg _) _))] using hDefect.bound hε
  filter_upwards [hDefectBound] with i hi
  have hUpperDefect :
      (method.phi (κ (i + 1)) 0 1 - method.phi (κ (i + 1)) 0 0) -
          (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0 ≤
        ε * ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ) :=
    (abs_le.mp hi).2
  nlinarith [hUpperDefect]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: after shifting to `i ↦ κ (i + 1)`, the remaining
analytic task is to prove eventual sufficient decrease for the full initial trial `β = 1`
entirely on the pointwise-positive active tail. -/
private lemma eventually_fullStepDecreaseAtZero_shifted_of_trialPoint_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    ∀ᶠ i : ℕ in atTop,
      powellYuanSufficientDecrease
        (method.phi (κ (i + 1)) 0)
        (method.phiDerivAtZero (κ (i + 1)) 0)
        method.μ
        1 := by
  have hObjectiveC1Local : ContDiff ℝ 1 problem.objective := hObjectiveC2Local.of_le (by norm_num)
  have hConstraintC1Local : ∀ i : Fin m, ContDiff ℝ 1 (problem.constraint i) := fun i ↦
    (hConstraintC2Local i).of_le (by norm_num)
  have hκShiftPos : ∀ t : ℕ, 1 ≤ κ (t + 1) := by
    intro t
    have hPosLt : 0 < κ (t + 1) := lt_of_le_of_lt (Nat.zero_le _) (hκLocal (Nat.zero_lt_succ t))
    exact Nat.succ_le_of_lt hPosLt
  have hNullspaceCurvatureActual :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (method.constraintJacobian (method.iterate k)).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.hessianOperator k d) :=
    nullspaceCurvatureActual_of_noTermination
      problem
      method
      hNullspaceCurvatureLocal
      hNoTermination
  rcases
      actualTailData_of_sourceTrialLittleO
        problem
        method
        hObjectiveC1Local
        hConstraintC1Local
        hxBoundedLocal
        hdBoundedLocal
        hBBoundedLocal
        hAFullColumnRankLocal
        hδLocal
        hNullspaceCurvatureLocal
        hxstarLocal
        κ
        hκLocal
        hNoTermination
        htrial with
    ⟨hActualIterateTail, _hActualDirectionTail, _hActualTrialTail, _hSigmaTail⟩
  have hShiftIterateTail :
      Tendsto (fun i : ℕ ↦ method.iterate (κ (i + 1))) atTop (nhds xStar) := by
    -- Shift the actual iterate tail once so positivity is pointwise on the active branch.
    exact hActualIterateTail.comp (Filter.tendsto_add_atTop_nat 1)
  rcases
      eventually_initialSlopeBudget_of_trialTail
        problem
        method
        hConstraintC1Local
        hAFullColumnRankLocal
        hδLocal
        hBBoundedLocal
        hNoTermination
        hNullspaceCurvatureActual
        (κ := fun i : ℕ ↦ κ (i + 1))
        (xStar := xStar)
        hκShiftPos
        hShiftIterateTail with
    ⟨ν, hν_pos, hSlopeBudget⟩
  let ε : ℝ := ((1 / 2 : ℝ) - method.μ) * ν
  have hε_pos : 0 < ε := by
    dsimp [ε]
    nlinarith [hν_pos, method.toPowellYuanMethod.mu_mem.2]
  have hUpperEstimate :=
    eventually_fullStepEndpointUpperEstimate_shifted
      problem
      method
      hObjectiveC2Local
      hConstraintC2Local
      hxBoundedLocal
      hdBoundedLocal
      hBBoundedLocal
      hAFullColumnRankLocal
      hδLocal
      hNullspaceCurvatureLocal
      hxstarLocal
      κ
      hκLocal
      hNoTermination
      htrial
      (ε := ε)
      hε_pos
  filter_upwards [hUpperEstimate, hSlopeBudget] with i hUpper hSlope
  rw [powellYuanSufficientDecrease_iff]
  -- Combine the endpoint estimate with the negative initial-slope budget on the shifted tail.
  have hScalar :
      (1 / 2 : ℝ) * method.phiDerivAtZero (κ (i + 1)) 0 +
          ε * ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ) ≤
        method.μ * method.phiDerivAtZero (κ (i + 1)) 0 := by
    have hMuGapNonneg : 0 ≤ (1 / 2 : ℝ) - method.μ := by
      linarith [method.toPowellYuanMethod.mu_mem.2]
    have hScaledSlope :
        ((1 / 2 : ℝ) - method.μ) * method.phiDerivAtZero (κ (i + 1)) 0 ≤
          -(((1 / 2 : ℝ) - method.μ) * ν) *
            ‖method.searchDirection (κ (i + 1))‖ ^ (2 : ℕ) := by
      have :=
        mul_le_mul_of_nonneg_left hSlope hMuGapNonneg
      simpa [mul_assoc, mul_left_comm, mul_comm] using this
    dsimp [ε]
    nlinarith [hScaledSlope]
  nlinarith [hUpper, hScalar]

omit problem method hObjectiveC1 hConstraintC1 hx_bounded hd_bounded hB_bounded
  hA_fullColumnRank hδ hNullspaceCurvature hxstar κ hκ in
/-- Helper for Chapter12 Lemma 12.7.4: on the active branch, the only missing analytic step is
to show that the initial full trial `β = 1` eventually satisfies the Powell-Yuan
sufficient-decrease test at inner index `0`. -/
private lemma eventually_fullStepDecreaseAtZero_of_trialPoint_isLittleO
    (problem : EqualityConstrainedProblem n m)
    (method : SmoothExactPenaltyMethodRunFor problem)
    (hObjectiveC2Local : ContDiff ℝ 2 problem.objective)
    (hConstraintC2Local : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hxBoundedLocal : Bornology.IsBounded (Set.range method.sourceIterate))
    (hdBoundedLocal : Bornology.IsBounded (Set.range method.sourceSearchDirection))
    (hBBoundedLocal : Bornology.IsBounded (Set.range method.sourceHessianOperator))
    (hAFullColumnRankLocal :
      ∀ x : Point n,
        Function.Injective (Matrix.toEuclideanLin (problem.constraintGradientMatrix x)))
    {δ : ℝ} (hδLocal : 0 < δ)
    (hNullspaceCurvatureLocal :
      ∀ k : ℕ, 1 ≤ k → ∀ d : Point n,
        (Matrix.toEuclideanLin
          (problem.constraintGradientMatrix (method.sourceIterate k))).adjoint d = 0 →
          δ * ‖d‖ ^ (2 : ℕ) ≤ inner ℝ d (method.sourceHessianOperator k d))
    {xStar : Point n}
    (hxstarLocal : Tendsto method.sourceIterate atTop (nhds xStar))
    (κ : ℕ → ℕ)
    (hκLocal : StrictMono κ)
    (hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j)
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    ∀ᶠ i : ℕ in atTop,
      powellYuanSufficientDecrease
        (method.phi (κ i) 0)
        (method.phiDerivAtZero (κ i) 0)
        method.μ
        1 := by
  have hShift :
      ∀ᶠ i : ℕ in atTop,
        powellYuanSufficientDecrease
          (method.phi (κ (i + 1)) 0)
          (method.phiDerivAtZero (κ (i + 1)) 0)
          method.μ
          1 :=
    eventually_fullStepDecreaseAtZero_shifted_of_trialPoint_isLittleO
      (problem := problem)
      (method := method)
      (hObjectiveC2Local := hObjectiveC2Local)
      (hConstraintC2Local := hConstraintC2Local)
      (hxBoundedLocal := hxBoundedLocal)
      (hdBoundedLocal := hdBoundedLocal)
      (hBBoundedLocal := hBBoundedLocal)
      (hAFullColumnRankLocal := hAFullColumnRankLocal)
      (hδLocal := hδLocal)
      (hNullspaceCurvatureLocal := hNullspaceCurvatureLocal)
      (hxstarLocal := hxstarLocal)
      (κ := κ)
      (hκLocal := hκLocal)
      (hNoTermination := hNoTermination)
      (htrial := htrial)
  rw [Filter.eventually_atTop] at hShift ⊢
  rcases hShift with ⟨K, hK⟩
  refine ⟨K + 1, ?_⟩
  intro i hi
  have hKi : K < i := lt_of_lt_of_le (Nat.lt_succ_self K) hi
  have hKiPred : K ≤ i - 1 := Nat.le_pred_of_lt hKi
  have hiPos : 0 < i := lt_of_lt_of_le (Nat.zero_lt_succ K) hi
  have hiEq : i - 1 + 1 = i := Nat.sub_add_cancel (Nat.succ_le_of_lt hiPos)
  -- The original index is recovered by stripping one predecessor from the shifted tail.
  simpa [hiEq] using hK (i - 1) hKiPred

omit hObjectiveC1 hConstraintC1

/-- Lemma 12 7 4: assume that the hypotheses of `Chapter12 Lemma 12.7.2` hold for the
fixed equality-constrained problem `problem` and source-facing Section 12.7 smooth exact penalty
run `method`, that the objective and each equality constraint are twice continuously
differentiable as used in `(12.7.16)` and `(12.7.17)`, and that the source iterate sequence
`x_k` converges to `xStar`. For any
subsequence `κ`, if the trial-point error satisfies the literal source condition `(12.7.12)`
`‖x_(κ i) + d_(κ i) - xStar‖ = o(‖x_(κ i) - xStar‖)`,
then the source Step-4 update is eventually the full trial-step identity
`x_(κ i + 1) = x_(κ i) + d_(κ i)`. -/
theorem eventually_fullStep_along_subsequence_of_trialPoint_isLittleO
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (htrial :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖)) :
    ∀ᶠ i : ℕ in atTop,
      method.sourceIterate (κ i + 1) =
        method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) := by
  classical
  by_cases hTerminated : ∃ j : ℕ, 1 ≤ j ∧ method.terminatedAt j
  · let j0 : ℕ := Nat.find hTerminated
    have hj0_ge1 : 1 ≤ j0 := (Nat.find_spec hTerminated).1
    have hj0_term : method.terminatedAt j0 := (Nat.find_spec hTerminated).2
    have hNoEarlier :
        ∀ j : ℕ, 1 ≤ j → j < j0 → ¬ method.terminatedAt j := by
      intro j hj hlt hjTerm
      exact (Nat.not_lt_of_ge (Nat.find_min' hTerminated ⟨hj, hjTerm⟩)) hlt
    rw [Filter.eventually_atTop]
    refine ⟨j0 + 1, ?_⟩
    intro i hi
    have hj0_lt_i : j0 < i := lt_of_lt_of_le (Nat.lt_succ_self j0) hi
    have hκi_gt : j0 < κ i := lt_of_lt_of_le hj0_lt_i (selfLeOfStrictMonoNat hκ i)
    have hκiSucc_gt : j0 < κ i + 1 := lt_of_lt_of_le hκi_gt (Nat.le_succ _)
    calc
      method.sourceIterate (κ i + 1) = method.iterate j0 :=
        sourceIterate_eq_iterate_of_firstTermination_tail
          (problem := problem)
          method
          hj0_ge1
          hj0_term
          hNoEarlier
          hκiSucc_gt
      _ = method.iterate j0 + 0 := by simp
      _ = method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) := by
            rw [sourceIterate_eq_iterate_of_firstTermination_tail
                  (problem := problem)
                  method
                  hj0_ge1
                  hj0_term
                  hNoEarlier
                  hκi_gt,
                sourceSearchDirection_eq_zero_of_firstTermination_tail
                  (problem := problem)
                  method
                  hj0_ge1
                  hj0_term
                  hNoEarlier
                  hκi_gt]
  · have hNoTermination : ∀ j : ℕ, 1 ≤ j → ¬ method.terminatedAt j := by
      intro j hj hjTerm
      exact hTerminated ⟨j, hj, hjTerm⟩
    have hFullStepDecrease :
        ∀ᶠ i : ℕ in atTop,
          powellYuanSufficientDecrease
            (method.phi (κ i) 0)
            (method.phiDerivAtZero (κ i) 0)
            method.μ
            1 :=
      eventually_fullStepDecreaseAtZero_of_trialPoint_isLittleO
        (problem := problem)
        (method := method)
        (hObjectiveC2Local := hObjectiveC2)
        (hConstraintC2Local := hConstraintC2)
        (hxBoundedLocal := hx_bounded)
        (hdBoundedLocal := hd_bounded)
        (hBBoundedLocal := hB_bounded)
        (hAFullColumnRankLocal := hA_fullColumnRank)
        (hδLocal := hδ)
        (hNullspaceCurvatureLocal := hNullspaceCurvature)
        (hxstarLocal := hxstar)
        (κ := κ)
        (hκLocal := hκ)
        (hNoTermination := hNoTermination)
        (htrial := htrial)
    have hκEventuallyPos : ∀ᶠ i : ℕ in atTop, 1 ≤ κ i := by
      filter_upwards [eventually_ge_atTop 1] with i hi
      exact le_trans hi (selfLeOfStrictMonoNat hκ i)
    filter_upwards [hFullStepDecrease, hκEventuallyPos] with i hDecrease hk
    have hNotTerminated : ¬ method.terminatedAt (κ i) :=
      hNoTermination (κ i) hk
    have hNoUpTo :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ i ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hNoUpToSucc :
        ¬ ∃ j : ℕ, 1 ≤ j ∧ j ≤ κ i + 1 ∧ method.terminatedAt j := by
      intro hHit
      rcases hHit with ⟨j, hj1, _hjk, hjTerm⟩
      exact hNoTermination j hj1 hjTerm
    have hStep :
        method.stepSizeAt (κ i) = 1 :=
      stepSizeAt_eq_one_of_fullStepDecreaseAtZero
        problem
        method
        hk
        hNotTerminated
        hDecrease
    calc
      method.sourceIterate (κ i + 1) = method.iterate (κ i + 1) := by
        exact
          SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
            method.toSmoothExactPenaltyMethod
            hNoUpToSucc
      _ =
          powellYuanTrialPoint
            (method.iterate (κ i))
            (method.searchDirection (κ i))
            (method.stepSizeAt (κ i)) := by
              exact method.iterate_succ_eq_trialPoint hk hNotTerminated
      _ = method.iterate (κ i) + method.searchDirection (κ i) := by
            rw [powellYuanTrialPoint_eq, hStep]
            simp
      _ = method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) := by
            rw [(SmoothExactPenaltyMethod.sourceIterate_eq_iterate_of_no_terminatedAt
                  method.toSmoothExactPenaltyMethod
                  hNoUpTo).symm,
                (SmoothExactPenaltyMethod.sourceSearchDirection_eq_searchDirection_of_no_terminatedAt
                  method.toSmoothExactPenaltyMethod
                  hNoUpTo).symm]

/-- Under the natural denominator-zero compatibility on the source subsequence, the chapter
owner `HasSuperlinearlyConvergentStep` bridges to the literal little-`o` hypothesis, so the
same eventual source Step-4 update conclusion follows. -/
theorem eventually_fullStep_along_subsequence_of_trialPoint_superlinearStep
    (hObjectiveC2 : ContDiff ℝ 2 problem.objective)
    (hConstraintC2 : ∀ i : Fin m, ContDiff ℝ 2 (problem.constraint i))
    (hzero :
      ∀ᶠ i : ℕ in atTop,
        method.sourceIterate (κ i) = xStar →
          method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) = xStar)
    (htrial :
      HasSuperlinearlyConvergentStep
        (method.sourceIterate ∘ κ)
        (method.sourceSearchDirection ∘ κ)
        xStar) :
    ∀ᶠ i : ℕ in atTop,
      method.sourceIterate (κ i + 1) =
        method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) := by
  have hlittle :
      (fun i : ℕ ↦
        ‖method.sourceIterate (κ i) + method.sourceSearchDirection (κ i) - xStar‖) =o[atTop]
        (fun i : ℕ ↦ ‖method.sourceIterate (κ i) - xStar‖) :=
    (hasSuperlinearlyConvergentStep_iff_isLittleO
      (method.sourceIterate ∘ κ)
      (method.sourceSearchDirection ∘ κ)
      xStar
      hzero).1 htrial
  simpa [Function.comp] using
    eventually_fullStep_along_subsequence_of_trialPoint_isLittleO
      (problem := problem)
      (method := method)
      (hx_bounded := hx_bounded)
      (hd_bounded := hd_bounded)
      (hB_bounded := hB_bounded)
      (hA_fullColumnRank := hA_fullColumnRank)
      (hδ := hδ)
      (hNullspaceCurvature := hNullspaceCurvature)
      (hxstar := hxstar)
      (κ := κ)
      (hκ := hκ)
      (hObjectiveC2 := hObjectiveC2)
      (hConstraintC2 := hConstraintC2)
      (htrial := hlittle)

end
