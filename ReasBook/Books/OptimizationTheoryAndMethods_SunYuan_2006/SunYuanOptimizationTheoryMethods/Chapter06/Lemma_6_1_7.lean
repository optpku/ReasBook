/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_1_1
import SunYuanOptimizationTheoryMethods.Chapter06.Assumption_6_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_6
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7.ClosureNeighborhood
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7.SourceFaithful
import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_7.Stage

noncomputable section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

open scoped Matrix.Norms.L2Operator

namespace TrustRegionAlgorithm

/-- Helper for Chapter06 Lemma 6.1.7: an active iteration whose gradient norm is bounded below
by `ε` inherits the source lower bound from Lemma `6.1.5` with any positive uniform Hessian
bound `β`. -/
private lemma predictedReductionLowerBound_of_activeAt_ofGradientLowerBound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {β ε : ℝ}
    (hβpos : 0 < β)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    {k : ℕ} (hk : A.activeAt k)
    (hε_nonneg : 0 ≤ ε)
    (hε : ε ≤ A.gradientNormAt k) :
    ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β) ≤
      (A.subproblem k).predictedReduction (A.s k) := by
  -- Start from the packaged Lemma 6.1.5 lower bound on the canonical subproblem owner.
  have hPredRaw :
      (if _ : (A.subproblem k).hessianOperatorNorm = 0 then
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k
        else
          (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    simpa [TrustRegionAlgorithm.subproblem, TrustRegionAlgorithm.gradientNormAt_eq] using
      (A.subproblem k).predictedReductionLowerBound_ofApproximateSolution
        A.β₂ (A.s k) A.beta2_mem (A.step_isApproximateSolution_of_activeAt k hk)
  have hCoeffNonneg : 0 ≤ (1 / 2 : ℝ) * A.β₂ := by
    nlinarith [A.beta2_mem.1]
  -- Compare the source lower bound at `ε` with the packaged lower bound at `‖g_k‖`.
  by_cases hB : (A.subproblem k).hessianOperatorNorm = 0
  · have hMinNonneg : 0 ≤ min (A.Δ k) (ε / β) := by
      refine le_min (A.delta_mem k).1.le ?_
      exact div_nonneg hε_nonneg hβpos.le
    have hScaled :
        ε * min (A.Δ k) (ε / β) ≤ A.gradientNormAt k * A.Δ k := by
      have hMinLe : min (A.Δ k) (ε / β) ≤ A.Δ k := min_le_left _ _
      have hStep1 :
          ε * min (A.Δ k) (ε / β) ≤ ε * A.Δ k := by
        exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
      have hStep2 :
          ε * A.Δ k ≤ A.gradientNormAt k * A.Δ k := by
        exact mul_le_mul_of_nonneg_right hε (A.delta_mem k).1.le
      exact le_trans hStep1 hStep2
    calc
      ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
          = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
      _ ≤ ((1 / 2 : ℝ) * A.β₂) * (A.gradientNormAt k * A.Δ k) := by
        exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
      _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k * A.Δ k := by ring
      _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
        simpa [hB] using hPredRaw
  · have hNormB_nonneg : 0 ≤ (A.subproblem k).hessianOperatorNorm := by
      rw [TrustRegionSubproblem.hessianOperatorNorm_eq]
      exact
        (show 0 ≤ ‖((A.subproblem k).hessianApprox : Matrix (Fin n) (Fin n) ℝ)‖ from
          norm_nonneg ((A.subproblem k).hessianApprox : Matrix (Fin n) (Fin n) ℝ))
    have hQuotLe :
        ε / β ≤ A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
      have hNormB_pos : 0 < (A.subproblem k).hessianOperatorNorm :=
        lt_of_le_of_ne hNormB_nonneg (Ne.symm hB)
      have hFirst :
          ε / β ≤ ε / (A.subproblem k).hessianOperatorNorm := by
        exact div_le_div_of_nonneg_left hε_nonneg hNormB_pos (hhessian k)
      have hSecond :
          ε / (A.subproblem k).hessianOperatorNorm ≤
            A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm := by
        exact div_le_div_of_nonneg_right hε hNormB_nonneg
      exact le_trans hFirst hSecond
    have hMinNonneg :
        0 ≤ min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
      refine le_min (A.delta_mem k).1.le ?_
      have hGradNonneg : 0 ≤ A.gradientNormAt k := by
        simp [TrustRegionAlgorithm.gradientNormAt_eq]
      exact div_nonneg hGradNonneg hNormB_nonneg
    have hScaled :
        ε * min (A.Δ k) (ε / β) ≤
          A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
      have hMinLe :
          min (A.Δ k) (ε / β) ≤
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        exact min_le_min_left _ hQuotLe
      have hStep1 :
          ε * min (A.Δ k) (ε / β) ≤
            ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        exact mul_le_mul_of_nonneg_left hMinLe hε_nonneg
      have hStep2 :
          ε * min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) ≤
            A.gradientNormAt k *
              min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by
        exact mul_le_mul_of_nonneg_right hε hMinNonneg
      exact le_trans hStep1 hStep2
    calc
      ((1 / 2 : ℝ) * A.β₂ * ε) * min (A.Δ k) (ε / β)
          = ((1 / 2 : ℝ) * A.β₂) * (ε * min (A.Δ k) (ε / β)) := by ring
      _ ≤ ((1 / 2 : ℝ) * A.β₂) *
          (A.gradientNormAt k *
            min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm)) := by
        exact mul_le_mul_of_nonneg_left hScaled hCoeffNonneg
      _ = (1 / 2 : ℝ) * A.β₂ * A.gradientNormAt k *
          min (A.Δ k) (A.gradientNormAt k / (A.subproblem k).hessianOperatorNorm) := by ring
      _ ≤ (A.subproblem k).predictedReduction (A.s k) := by
        simpa [hB] using hPredRaw

/-- Helper for Chapter06 Lemma 6.1.7: once the trust-region radius is small enough at a genuine
textbook stage, the model-agreement error is dominated by the predicted-reduction lower bound,
so the reduction ratio lies within `1 - η₂` of `1`. -/
private lemma ratioCloseToOne_of_textbookStage_smallRadius
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    {β hessianBound etaTilde deltaC cSmall deltaTilde : ℝ}
    {C : ℝ → ℝ}
    {ε : ℝ} (hε : 0 < ε)
    (hβpos : 0 < β)
    (hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β)
    (hhessianBound_nonneg : 0 ≤ hessianBound)
    (hetaTilde : 0 < etaTilde)
    (hStepNorm : ∀ k : ℕ, ‖A.s k‖ ≤ etaTilde * A.Δ k)
    (hCsmall : ∀ {x : ℝ}, dist x 0 < deltaC → dist (C x) 0 < cSmall)
    (hModel : ∀ k : ℕ,
      A.textbookStageAt k → ‖A.s k‖ < deltaC →
      |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
          (A.subproblem k).predictedReduction (A.s k)| ≤
        (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) +
          (C ‖A.s k‖) * ‖A.s k‖)
    (hcSmall_nonneg : 0 ≤ cSmall)
    (hcBudget :
      cSmall * etaTilde ≤
        (1 - A.η2) * ((1 / 2 : ℝ) * A.β₂ * ε) / 2)
    (hDeltaEps : deltaTilde ≤ ε / β)
    (hDeltaQuad : deltaTilde ≤ (1 - A.η2) * ((1 / 2 : ℝ) * A.β₂ * ε) /
        (hessianBound * etaTilde ^ (2 : ℕ) + 1))
    (hDeltaLin : deltaTilde ≤ deltaC / (2 * etaTilde))
    {k : ℕ} (hkStage : A.textbookStageAt k) (hGradLower : ε ≤ A.gradientNormAt k)
    (hkDelta : A.Δ k < deltaTilde) :
    |A.r k - 1| ≤ 1 - A.η2 := by
  let predCoeff : ℝ := (1 / 2 : ℝ) * A.β₂ * ε
  let halfBudget : ℝ := ((1 - A.η2) * predCoeff) / 2
  have hkActive : A.activeAt k :=
    A.activeAt_of_textbookStageAt hkStage
  have hPredPos : 0 < (A.subproblem k).predictedReduction (A.s k) :=
    A.predictedReduction_pos_of_activeAt k hkActive
  have hPredLowerRaw :
      predCoeff * min (A.Δ k) (ε / β) ≤
        (A.subproblem k).predictedReduction (A.s k) := by
    simpa [predCoeff] using
      A.predictedReductionLowerBound_of_activeAt_ofGradientLowerBound
        hβpos hhessian hkActive hε.le hGradLower
  have hDelta_le_eps : A.Δ k ≤ ε / β := by
    exact le_of_lt (lt_of_lt_of_le hkDelta hDeltaEps)
  have hPredLower :
      predCoeff * A.Δ k ≤ (A.subproblem k).predictedReduction (A.s k) := by
    simpa [min_eq_left hDelta_le_eps, predCoeff] using hPredLowerRaw
  have hStepBound : ‖A.s k‖ ≤ etaTilde * A.Δ k :=
    hStepNorm k
  have hDelta_nonneg : 0 ≤ A.Δ k := (A.delta_mem k).1.le
  have hPredCoeffPos : 0 < predCoeff := by
    dsimp [predCoeff]
    nlinarith [A.beta2_mem.1, hε]
  have hGapPos : 0 < 1 - A.η2 := by
    nlinarith [A.eta2_lt_one]
  have hHalfBudgetNonneg : 0 ≤ halfBudget := by
    dsimp [halfBudget]
    nlinarith [hGapPos, hPredCoeffPos]
  -- First force the quadratic Taylor remainder below half of the available ratio budget.
  have hQuadBudget :
      (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) ≤ halfBudget * A.Δ k := by
    have hDelta_lt_quad :
        A.Δ k <
          (1 - A.η2) * predCoeff / (hessianBound * etaTilde ^ (2 : ℕ) + 1) :=
      lt_of_lt_of_le hkDelta hDeltaQuad
    have hQuadDenPos : 0 < hessianBound * etaTilde ^ (2 : ℕ) + 1 := by
      positivity
    have hQuadMain :
        hessianBound * etaTilde ^ (2 : ℕ) * A.Δ k < (1 - A.η2) * predCoeff := by
      have hMul :
          (hessianBound * etaTilde ^ (2 : ℕ) + 1) * A.Δ k <
            (1 - A.η2) * predCoeff := by
        have hMul' := (lt_div_iff₀ hQuadDenPos).mp hDelta_lt_quad
        simpa [mul_comm, mul_left_comm, mul_assoc] using hMul'
      have hMono :
          hessianBound * etaTilde ^ (2 : ℕ) * A.Δ k ≤
            (hessianBound * etaTilde ^ (2 : ℕ) + 1) * A.Δ k := by
        have : hessianBound * etaTilde ^ (2 : ℕ) ≤ hessianBound * etaTilde ^ (2 : ℕ) + 1 := by
          linarith
        exact mul_le_mul_of_nonneg_right this hDelta_nonneg
      exact lt_of_le_of_lt hMono hMul
    have hQuadCoeff :
        (1 / 2 : ℝ) * hessianBound * etaTilde ^ (2 : ℕ) * A.Δ k ≤ halfBudget := by
      calc
        (1 / 2 : ℝ) * hessianBound * etaTilde ^ (2 : ℕ) * A.Δ k
            = (1 / 2 : ℝ) * (hessianBound * etaTilde ^ (2 : ℕ) * A.Δ k) := by ring
        _ ≤ (1 / 2 : ℝ) * ((1 - A.η2) * predCoeff) := by
          exact mul_le_mul_of_nonneg_left hQuadMain.le (show 0 ≤ (1 / 2 : ℝ) by norm_num)
        _ = halfBudget := by
          dsimp [halfBudget]
          ring
    have hStepSq :
        ‖A.s k‖ ^ (2 : ℕ) ≤ etaTilde ^ (2 : ℕ) * (A.Δ k) ^ (2 : ℕ) := by
      nlinarith [hStepBound, norm_nonneg (A.s k), hetaTilde.le, hDelta_nonneg]
    have hQuadModelBound :
        (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) ≤
          (1 / 2 : ℝ) * hessianBound * etaTilde ^ (2 : ℕ) * (A.Δ k) ^ (2 : ℕ) := by
      nlinarith [hStepSq, hhessianBound_nonneg]
    have hQuadCoeffScaled :
        (1 / 2 : ℝ) * hessianBound * etaTilde ^ (2 : ℕ) * (A.Δ k) ^ (2 : ℕ) ≤
          halfBudget * A.Δ k := by
      have hScaled := mul_le_mul_of_nonneg_right hQuadCoeff hDelta_nonneg
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hScaled
    exact le_trans hQuadModelBound hQuadCoeffScaled
  -- Next squeeze the lower-order remainder via the `C t → 0` estimate and the step-size bound.
  have hNormSmall :
      ‖A.s k‖ < deltaC := by
    have hDelta_lt_lin : A.Δ k < deltaC / (2 * etaTilde) :=
      lt_of_lt_of_le hkDelta hDeltaLin
    have hEtaDelta :
        etaTilde * A.Δ k < deltaC / 2 := by
      have hScaled :
          (2 * etaTilde) * A.Δ k < deltaC := by
        have hScaled' := (lt_div_iff₀ (show 0 < 2 * etaTilde by positivity)).mp hDelta_lt_lin
        simpa [mul_assoc, mul_left_comm, mul_comm] using hScaled'
      nlinarith
    exact lt_of_le_of_lt hStepBound (by nlinarith [hEtaDelta])
  have hCValueSmall :
      |C ‖A.s k‖| < cSmall := by
    have hDistNorm : dist ‖A.s k‖ (0 : ℝ) < deltaC := by
      simpa [Real.dist_eq] using hNormSmall
    have hDistValue := hCsmall hDistNorm
    simpa [Real.dist_eq] using hDistValue
  have hLinearBudget :
      (C ‖A.s k‖) * ‖A.s k‖ ≤ halfBudget * A.Δ k := by
    have hAbsLinear :
        (C ‖A.s k‖) * ‖A.s k‖ ≤ |C ‖A.s k‖| * ‖A.s k‖ := by
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right (le_abs_self (C ‖A.s k‖)) (norm_nonneg (A.s k))
    have hAbsBound :
        |C ‖A.s k‖| * ‖A.s k‖ ≤ cSmall * (etaTilde * A.Δ k) := by
      exact mul_le_mul hCValueSmall.le hStepBound (norm_nonneg _) hcSmall_nonneg
    have hBudget :
        cSmall * (etaTilde * A.Δ k) ≤ halfBudget * A.Δ k := by
      have hScaled := mul_le_mul_of_nonneg_right hcBudget hDelta_nonneg
      simpa [predCoeff, halfBudget, mul_assoc, mul_left_comm, mul_comm] using hScaled
    exact le_trans hAbsLinear (le_trans hAbsBound hBudget)
  have hError :
      |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
          (A.subproblem k).predictedReduction (A.s k)| ≤
        (1 - A.η2) * predCoeff * A.Δ k := by
    have hModelBound := hModel k hkStage hNormSmall
    have hRhs :
        (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) + (C ‖A.s k‖) * ‖A.s k‖ ≤
          (1 - A.η2) * predCoeff * A.Δ k := by
      have hRhsHalf :
          (1 / 2 : ℝ) * hessianBound * ‖A.s k‖ ^ (2 : ℕ) + (C ‖A.s k‖) * ‖A.s k‖ ≤
            halfBudget * A.Δ k + halfBudget * A.Δ k := by
        exact add_le_add hQuadBudget hLinearBudget
      have hHalfEq :
          halfBudget * A.Δ k + halfBudget * A.Δ k =
            (1 - A.η2) * predCoeff * A.Δ k := by
        dsimp [halfBudget]
        ring
      exact hRhsHalf.trans (by simp [hHalfEq])
    exact le_trans hModelBound hRhs
  -- Rewrite the ratio and divide by the positive predicted reduction.
  have hRatioEq :
      |A.r k - 1| =
        |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
            (A.subproblem k).predictedReduction (A.s k)| /
          (A.subproblem k).predictedReduction (A.s k) := by
    have hRewrite :
        TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
            (A.subproblem k).predictedReduction (A.s k) - 1
          =
            (TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
                (A.subproblem k).predictedReduction (A.s k)) /
              (A.subproblem k).predictedReduction (A.s k) := by
      field_simp [hPredPos.ne']
    calc
      |A.r k - 1|
          = |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) /
              (A.subproblem k).predictedReduction (A.s k) - 1| := by
              rw [A.ratio_eq k hkActive, TrustRegionSubproblem.reductionRatio_eq,
                TrustRegionAlgorithm.subproblem]
      _ = |(TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
              (A.subproblem k).predictedReduction (A.s k)) /
            (A.subproblem k).predictedReduction (A.s k)| := by
            rw [hRewrite]
      _ = |TrustRegionSubproblem.actualReduction (A.x k) f (A.s k) -
              (A.subproblem k).predictedReduction (A.s k)| /
            (A.subproblem k).predictedReduction (A.s k) := by
            rw [abs_div, abs_of_pos hPredPos]
  have hPredBound :
      (1 - A.η2) * predCoeff * A.Δ k ≤
        (1 - A.η2) * (A.subproblem k).predictedReduction (A.s k) := by
    have hScaled := mul_le_mul_of_nonneg_left hPredLower hGapPos.le
    simpa [mul_assoc] using hScaled
  rw [hRatioEq]
  refine (div_le_iff₀ hPredPos).2 ?_
  exact le_trans hError hPredBound

/-- Helper for Chapter06 Lemma `6.1.7`: the closure-neighborhood companion hypothesis is exactly
the model-error neighborhood package required by Lemma `6.1.6`. -/
private instance modelErrorNeighborhood_ofClosureTrialNeighborhood
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s] :
    TrustRegionAssumptionA0ModelErrorNeighborhood f A.x0 A.subproblem A.s :=
  let hClosure :
      TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s :=
    inferInstance
  { toTrustRegionAssumptionA0 := hClosure.toTrustRegionAssumptionA0
    exists_closureTrialNeighborhood := hClosure.exists_closureTrialNeighborhood }

/-- Helper for Chapter06 Lemma `6.1.7`: if the reduction ratio stays within `1 - η₂` of `1`,
then the iteration is very successful. -/
private lemma verySuccessfulAt_of_abs_sub_one_le
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    {k : ℕ} (hClose : |A.r k - 1| ≤ 1 - A.η2) :
    A.verySuccessfulAt k := by
  have hBounds := abs_le.mp hClose
  -- The lower half of the absolute-value estimate gives the required `η₂ ≤ r_k`.
  dsimp [TrustRegionAlgorithm.verySuccessfulAt]
  nlinarith [hBounds.1, A.eta2_lt_one]

/-- Helper for Chapter06 Lemma `6.1.7`: the analytic threshold core.
Under Assumption `(A₀)`, the closure-neighborhood regularity needed for the model-agreement
estimate `(6.1.23)`, and a positive gradient lower bound `ε`, sufficiently small textbook-stage
trust-region radii are very successful, hence successful. The labeled source-facing theorem below
packages the textbook radius conclusion separately through the Step-6 source-faithful companion
assumption from `Lemma_6_1_7.SourceFaithful`. -/
theorem existsVerySuccessfulThreshold_of_gradientLowerBound
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    {ε : ℝ} (hε : 0 < ε) :
    ∃ deltaTilde > 0,
      ∀ k : ℕ,
        A.textbookStageAt k →
        ε ≤ A.gradientNormAt k →
        A.Δ k < deltaTilde →
        A.verySuccessfulAt k ∧ A.successfulAt k := by
  let hA0 : TrustRegionAssumptionA0 f A.x0 A.subproblem A.s := inferInstance
  obtain ⟨β0, hβ0_nonneg, hhessian0⟩ := hA0.hessianBound_nonneg
  obtain ⟨etaTilde, hetaTilde, hStepNorm⟩ := hA0.step_norm_bounded
  obtain ⟨hessianBound, hhessianBound_nonneg, C, hModelControl⟩ :=
    A.trustRegionQuadraticModelErrorBound
  let β : ℝ := β0 + 1
  let predCoeff : ℝ := (1 / 2 : ℝ) * A.β₂ * ε
  let cSmall : ℝ := ((1 - A.η2) * predCoeff / 2) / etaTilde
  let quadThreshold : ℝ :=
    (1 - A.η2) * predCoeff / (hessianBound * etaTilde ^ (2 : ℕ) + 1)
  let linThreshold : ℝ := (0 : ℝ)
  have hβpos : 0 < β := by
    -- Enlarge the Hessian bound by `1` to obtain a strictly positive denominator.
    dsimp [β]
    linarith
  have hhessian : ∀ k : ℕ, (A.subproblem k).hessianOperatorNorm ≤ β := by
    intro k
    dsimp [β]
    linarith [hhessian0 k]
  have hPredCoeffPos : 0 < predCoeff := by
    -- The predicted-reduction coefficient is positive because `β₂` and `ε` are positive.
    dsimp [predCoeff]
    nlinarith [A.beta2_mem.1, hε]
  have hGapPos : 0 < 1 - A.η2 := by
    nlinarith [A.eta2_lt_one]
  have hcSmall_pos : 0 < cSmall := by
    -- Choose the linear-error budget as exactly half of the admissible ratio gap.
    dsimp [cSmall]
    exact div_pos (by positivity) hetaTilde
  have hNearC :
      {x : ℝ | dist (C x) 0 < cSmall} ∈ nhds (0 : ℝ) := by
    -- `C t → 0` lets us force the lower-order remainder below the chosen budget.
    simpa using! (Metric.tendsto_nhds.1 hModelControl.1) cSmall hcSmall_pos
  rcases Metric.mem_nhds_iff.1 hNearC with ⟨deltaC₀, hdeltaC₀, hdeltaC⟩
  obtain ⟨threshold, hthreshold, hLocal⟩ := hModelControl.2
  let deltaC := min deltaC₀ threshold
  have hdeltaC_pos : 0 < deltaC := lt_min hdeltaC₀ hthreshold
  let linThreshold : ℝ := deltaC / (2 * etaTilde)
  let deltaTilde : ℝ := min (ε / β) (min quadThreshold linThreshold)
  have hCsmall : ∀ {x : ℝ}, dist x 0 < deltaC → dist (C x) 0 < cSmall := by
    intro x hx


    exact hdeltaC (Metric.mem_ball.mpr (lt_of_lt_of_le hx (min_le_left _ _)))
  have hcSmall_nonneg : 0 ≤ cSmall := hcSmall_pos.le
  have hcBudget :
      cSmall * etaTilde ≤
        (1 - A.η2) * ((1 / 2 : ℝ) * A.β₂ * ε) / 2 := by
    -- The chosen `cSmall` is tailored so the linear-error contribution uses exactly half
    -- of the available ratio budget.
    have hEq :
        cSmall * etaTilde =
          (1 - A.η2) * ((1 / 2 : ℝ) * A.β₂ * ε) / 2 := by
      dsimp [cSmall, predCoeff]
      field_simp [hetaTilde.ne']

    exact le_of_eq hEq
  have hQuadThresholdPos : 0 < quadThreshold := by
    dsimp [quadThreshold]
    exact div_pos (by positivity) (by positivity)
  have hLinThresholdPos : 0 < linThreshold := by
    dsimp [linThreshold]
    exact div_pos hdeltaC_pos (by positivity)
  have hDeltaTildePos : 0 < deltaTilde := by
    -- The final radius threshold is the minimum of three positive source-side constraints.
    dsimp [deltaTilde]
    exact lt_min (div_pos hε hβpos) (lt_min hQuadThresholdPos hLinThresholdPos)
  refine ⟨deltaTilde, hDeltaTildePos, ?_⟩
  intro k hkStage hkGrad hkDelta
  have hDeltaEps : deltaTilde ≤ ε / β := by
    dsimp [deltaTilde]
    exact min_le_left _ _
  have hDeltaQuad : deltaTilde ≤ quadThreshold := by
    dsimp [deltaTilde]
    exact le_trans (min_le_right _ _) (min_le_left _ _)
  have hDeltaLin : deltaTilde ≤ deltaC / (2 * etaTilde) := by
    dsimp [deltaTilde, linThreshold]
    exact le_trans (min_le_right _ _) (min_le_right _ _)
  have hClose :
      |A.r k - 1| ≤ 1 - A.η2 := by
    -- Feed the three small-radius constraints into the prepared ratio estimate.
    simpa [predCoeff, quadThreshold] using
      A.ratioCloseToOne_of_textbookStage_smallRadius
        hε hβpos hhessian hhessianBound_nonneg hetaTilde hStepNorm hCsmall
        (fun k hk hs ↦ hLocal k hk (hs.trans_le (min_le_right _ _))) hcSmall_nonneg hcBudget hDeltaEps hDeltaQuad hDeltaLin hkStage hkGrad hkDelta
  have hVery : A.verySuccessfulAt k :=
    A.verySuccessfulAt_of_abs_sub_one_le hClose
  have hSuccessful : A.successfulAt k := by
    -- Very successful iterations are automatically successful because `η₁ ≤ η₂`.
    exact le_trans A.eta1_le_eta2 hVery
  exact ⟨hVery, hSuccessful⟩

/-- The positive stopping tolerance gives a lower bound at every active stage. -/
theorem existsVerySuccessfulThreshold_ofTrustRegionAssumptionA0
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    (hε : 0 < A.ε) :
    ∃ deltaTilde > 0,
      ∀ k : ℕ,
        A.textbookStageAt k →
        A.Δ k < deltaTilde →
        A.verySuccessfulAt k ∧ A.successfulAt k := by
  obtain ⟨δ, hδ, h⟩ := A.existsVerySuccessfulThreshold_of_gradientLowerBound hε
  exact ⟨δ, hδ, fun k hk ↦ h k hk (A.activeAt_of_textbookStageAt hk).le⟩

/-- Chapter06 Lemma 6.1.7: assume that Chapter 6 Assumption `(A₀)` holds together
with the closure-neighborhood regularity needed for the uniform
model-agreement estimate `(6.1.23)`. Then sufficiently small
textbook-stage trust-region radii are very successful and satisfy `Δ_k ≤ Δ_{k+1}`. -/
theorem existsVerySuccessfulThreshold_source_ofTrustRegionAssumptionA0
    {f : Point → ℝ} (A : TrustRegionAlgorithm n f)
    [TrustRegionAssumptionA0ClosureTrialNeighborhood f A.x0 A.subproblem A.s]
    [TrustRegionAssumptionA0Step6SourceFaithful A]
    (hε : 0 < A.ε) :
    ∃ deltaTilde > 0,
      ∀ k : ℕ,
        A.textbookStageAt k →
        A.Δ k < deltaTilde →
        A.verySuccessfulAt k ∧ A.Δ k ≤ A.Δ (k + 1) := by
  rcases A.existsVerySuccessfulThreshold_ofTrustRegionAssumptionA0 hε with
    ⟨deltaTilde, hDeltaTildePos, hThreshold⟩
  refine ⟨deltaTilde, hDeltaTildePos, ?_⟩
  intro k hkStage hkDelta
  rcases hThreshold k hkStage hkDelta with ⟨hVery, _⟩
  -- Reuse the source-faithful Step-6 bridge instead of reopening the radius-update cases.
  exact ⟨hVery, A.delta_nondecreasing_of_textbookStageAt_verySuccessful hkStage hVery⟩

end TrustRegionAlgorithm
