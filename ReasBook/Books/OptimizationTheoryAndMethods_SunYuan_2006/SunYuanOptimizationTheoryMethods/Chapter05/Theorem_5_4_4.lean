/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4.Assumptions
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4.SecantCondition
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4.Setup

noncomputable section

open Filter

section Chapter05Theorem544

variable {n : ℕ}

/-- Helper for Chapter05 Theorem 5.4.4: applying `A.B k` to the actual scaled quasi-Newton step
recovers the residual vector `-(A.α k) • F (A.x k)`. -/
lemma map_step_eq_neg_stepsize_smul_image
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (A : ScaledQuasiNewtonSetup F D)
    (k : ℕ) :
    A.B k (A.x (k + 1) - A.x k) = -(A.α k) • F (A.x k) := by
  -- Expand the update once and collapse `A.B k ∘ A.BInv k` with the chosen right inverse.
  rw [A.update]
  have hstep :
      A.x k - A.α k • A.BInv k (F (A.x k)) - A.x k =
        -(A.α k • A.BInv k (F (A.x k))) := by
    abel
  rw [hstep, ContinuousLinearMap.map_neg, ContinuousLinearMap.map_smul]
  simpa using congrArg (fun y : QuasiNewtonPoint n ↦ A.α k • y) (A.rightInverse k (F (A.x k)))

/-- Helper for Chapter05 Theorem 5.4.4: once `A.x` converges `Q`-superlinearly to the root
`h.xStar`, the residual ratio `‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖` tends to `0`. -/
lemma residualRatio_tendsto_zero_of_root_qsuper
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (h_map_xStar : F h.xStar = 0)
    (A : ScaledQuasiNewtonSetup F D)
    (_hx : Tendsto A.x atTop (nhds h.xStar))
    (h_qsuper : HasQSuperlinearConvergenceTo A.x h.xStar)
    (h_noHit : ∀ᶠ k in atTop, A.x k ≠ h.xStar) :
    Tendsto
      (fun k ↦ ‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖)
      atTop
      (nhds 0) := by
  let hStrong := h.toHasQuasiNewtonLocalConvergenceAssumptions h_map_xStar
  rcases normImageNearRoot_bounds F hStrong with
    ⟨ε, cLower, cUpper, hε_pos, hcLower_pos, hcUpper_pos, hBounds⟩
  have hErrTendsto :
      Tendsto (fun k ↦ ‖A.x k - h.xStar‖) atTop (nhds 0) := by
    -- The `Q`-superlinear owner already packages convergence of the iterates to `xStar`.
    have hSubTendsto :
        Tendsto (fun k ↦ A.x k - h.xStar) atTop (nhds (h.xStar - h.xStar)) := by
      exact h_qsuper.tendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ h.xStar) atTop (nhds h.xStar))
    simpa using hSubTendsto.norm
  have hErrNextTendsto :
      Tendsto (fun k ↦ ‖A.x (k + 1) - h.xStar‖) atTop (nhds 0) := by
    -- Shift the same error convergence to the next iterate.
    convert hErrTendsto.comp (Filter.tendsto_add_atTop_nat 1) using 1
    ext k
    simp [Function.comp]
  have hStepRatio :
      Tendsto
        (fun k ↦ ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖)
        atTop
        (nhds 1) :=
    hasQSuperlinearConvergenceTo_stepRatio_tendsto_one
      A.x h.xStar h_qsuper h_noHit
  have hNearNext :
      ∀ᶠ k in atTop, ‖A.x (k + 1) - h.xStar‖ < ε := by
    -- Near the root, the regular-zero upper bound controls the residual norm.
    exact hErrNextTendsto.eventually (Iio_mem_nhds hε_pos)
  have hHalfStep :
      ∀ᶠ k in atTop, (1 / 2 : ℝ) < ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖ := by
    -- The Chapter 1 step-ratio theorem keeps the step length comparable to the current error.
    exact hStepRatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hResidualNonneg :
      ∀ᶠ k in atTop, 0 ≤ ‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hResidualBound :
      ∀ᶠ k in atTop,
        ‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖ ≤
          (2 * cUpper) * qErrorRatio A.x h.xStar 1 k := by
    filter_upwards [hNearNext, hHalfStep, h_noHit] with k hkNear hkHalf hkNe
    have hkErrPos : 0 < ‖A.x k - h.xStar‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hkNe)
    have hkStepLower :
        (1 / 2 : ℝ) * ‖A.x k - h.xStar‖ < ‖A.x (k + 1) - A.x k‖ := by
      exact (lt_div_iff₀ hkErrPos).1 hkHalf
    have hkStepPos : 0 < ‖A.x (k + 1) - A.x k‖ := by
      nlinarith [hkStepLower]
    have hkCurrentOverStep :
        ‖A.x k - h.xStar‖ / ‖A.x (k + 1) - A.x k‖ ≤ 2 := by
      refine (div_le_iff₀ hkStepPos).2 ?_
      nlinarith [hkStepLower.le]
    have hkUpperImage :
        ‖F (A.x (k + 1))‖ ≤ cUpper * ‖A.x (k + 1) - h.xStar‖ :=
      (hBounds (y := A.x (k + 1)) (A.iterates_mem (k + 1)) (le_of_lt hkNear)).2
    have hkQEq :
        qErrorRatio A.x h.xStar 1 k =
          ‖A.x (k + 1) - h.xStar‖ / ‖A.x k - h.xStar‖ := by
      simp [qErrorRatio]
    calc
      ‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖
          ≤ (cUpper * ‖A.x (k + 1) - h.xStar‖) / ‖A.x (k + 1) - A.x k‖ := by
            exact div_le_div_of_nonneg_right hkUpperImage (le_of_lt hkStepPos)
      _ = cUpper * (‖A.x (k + 1) - h.xStar‖ / ‖A.x (k + 1) - A.x k‖) := by
            rw [mul_div_assoc]
      _ = cUpper *
            (qErrorRatio A.x h.xStar 1 k *
              (‖A.x k - h.xStar‖ / ‖A.x (k + 1) - A.x k‖)) := by
            rw [hkQEq]
            field_simp [hkErrPos.ne', hkStepPos.ne']
      _ ≤ cUpper * (qErrorRatio A.x h.xStar 1 k * 2) := by
            gcongr
            · rw [hkQEq]
              exact div_nonneg (norm_nonneg _) (norm_nonneg _)
      _ = (2 * cUpper) * qErrorRatio A.x h.xStar 1 k := by
            ring
  have hMajorTendsto :
      Tendsto (fun k ↦ (2 * cUpper) * qErrorRatio A.x h.xStar 1 k) atTop (nhds 0) := by
    -- The residual ratio is squeezed by the `Q`-error ratio from the convergence owner.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ 2 * cUpper) atTop (nhds (2 * cUpper))).mul
        h_qsuper.ratio_tendsto
  exact squeeze_zero' hResidualNonneg hResidualBound hMajorTendsto

/-- Helper for Chapter05 Theorem 5.4.4: under the root and `Q`-superlinear hypotheses, the
normalized source defect `‖-F (A.x k) - F'(xStar)(A.x (k + 1) - A.x k)‖ / ‖A.x (k + 1) - A.x k‖`
tends to `0`. -/
lemma sourceDefectRatio_tendsto_zero_of_root_qsuper
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (h_map_xStar : F h.xStar = 0)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_qsuper : HasQSuperlinearConvergenceTo A.x h.xStar)
    (h_noHit : ∀ᶠ k in atTop, A.x k ≠ h.xStar) :
    Tendsto
      (fun k ↦
        ‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
          ‖A.x (k + 1) - A.x k‖)
      atTop
      (nhds 0) := by
  let hStrong := h.toHasQuasiNewtonLocalConvergenceAssumptions h_map_xStar
  let remainderRatio : ℕ → ℝ := fun k ↦
    ‖F (A.x (k + 1)) - F (A.x k) -
        (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
      ‖A.x (k + 1) - A.x k‖
  have hRemainder :
      Tendsto remainderRatio atTop (nhds 0) := by
    -- The ordinary Chapter 5 linearization remainder estimate still applies at the rooted tail.
    have hxStarEq : hStrong.xStar = h.xStar := rfl
    convert normalizedLinearizationRemainder_tendstoZero F hStrong A.x A.iterates_mem hx using 1
    ext k
    simp [remainderRatio, hxStarEq]
  have hResidual :
      Tendsto
        (fun k ↦ ‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖)
        atTop
        (nhds 0) :=
    residualRatio_tendsto_zero_of_root_qsuper F h h_map_xStar A hx h_qsuper h_noHit
  have hStepRatio :
      Tendsto
        (fun k ↦ ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖)
        atTop
        (nhds 1) :=
    hasQSuperlinearConvergenceTo_stepRatio_tendsto_one
      A.x h.xStar h_qsuper h_noHit
  have hHalfStep :
      ∀ᶠ k in atTop, (1 / 2 : ℝ) < ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖ := by
    -- The source defect only needs the eventual positivity of the realized step length.
    exact hStepRatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hSourceNonneg :
      ∀ᶠ k in atTop,
        0 ≤
          ‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
            ‖A.x (k + 1) - A.x k‖ := by
    exact Eventually.of_forall fun k ↦ div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hSourceBound :
      ∀ᶠ k in atTop,
        ‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
            ‖A.x (k + 1) - A.x k‖ ≤
          remainderRatio k + (‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖) := by
    filter_upwards [hHalfStep, h_noHit] with k hkHalf hkNe
    let step := A.x (k + 1) - A.x k
    let sourceVec := -F (A.x k) - (fderiv ℝ F h.xStar) step
    let remainderVec := F (A.x (k + 1)) - F (A.x k) - (fderiv ℝ F h.xStar) step
    have hkErrPos : 0 < ‖A.x k - h.xStar‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hkNe)
    have hkStepPos : 0 < ‖step‖ := by
      have hkStepLower : (1 / 2 : ℝ) * ‖A.x k - h.xStar‖ < ‖step‖ := by
        exact (lt_div_iff₀ hkErrPos).1 hkHalf
      nlinarith [hkStepLower]
    have hDecomp :
        sourceVec = remainderVec - F (A.x (k + 1)) := by
      dsimp [sourceVec, remainderVec, step]
      abel
    have hNumLe :
        ‖sourceVec‖ ≤ ‖remainderVec‖ + ‖F (A.x (k + 1))‖ := by
      calc
        ‖sourceVec‖ = ‖remainderVec - F (A.x (k + 1))‖ := by rw [hDecomp]
        _ ≤ ‖remainderVec‖ + ‖F (A.x (k + 1))‖ := norm_sub_le _ _
    have hDivLe :
        ‖sourceVec‖ / ‖step‖ ≤
          (‖remainderVec‖ + ‖F (A.x (k + 1))‖) / ‖step‖ :=
      div_le_div_of_nonneg_right hNumLe (le_of_lt hkStepPos)
    simpa [remainderRatio, sourceVec, remainderVec, step, add_div] using hDivLe
  have hMajorTendsto :
      Tendsto
        (fun k ↦ remainderRatio k + (‖F (A.x (k + 1))‖ / ‖A.x (k + 1) - A.x k‖))
        atTop
        (nhds 0) := by
    -- The source defect splits into the linearization remainder and the next residual ratio.
    simpa using hRemainder.add hResidual
  exact squeeze_zero' hSourceNonneg hSourceBound hMajorTendsto

/-- Helper for Chapter05 Theorem 5.4.4: under the root, the raw secant condition, and
`Q`-superlinear convergence, the step sizes `A.α k` converge to `1`. -/
lemma stepsizes_tendsto_one_of_root_qsuper_rawSecant
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (h_map_xStar : F h.xStar = 0)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_qsuper : HasQSuperlinearConvergenceTo A.x h.xStar)
    (h_noHit : ∀ᶠ k in atTop, A.x k ≠ h.xStar) :
    Tendsto A.α atTop (nhds 1) := by
  let hStrong := h.toHasQuasiNewtonLocalConvergenceAssumptions h_map_xStar
  rcases normImageNearRoot_bounds F hStrong with
    ⟨ε, cLower, cUpper, hε_pos, hcLower_pos, hcUpper_pos, hBounds⟩
  have hErrTendsto :
      Tendsto (fun k ↦ ‖A.x k - h.xStar‖) atTop (nhds 0) := by
    -- The `Q`-superlinear hypothesis again gives the base error limit.
    have hSubTendsto :
        Tendsto (fun k ↦ A.x k - h.xStar) atTop (nhds (h.xStar - h.xStar)) := by
      exact h_qsuper.tendsto.sub
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ h.xStar) atTop (nhds h.xStar))
    simpa using hSubTendsto.norm
  have hStepRatio :
      Tendsto
        (fun k ↦ ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖)
        atTop
        (nhds 1) :=
    hasQSuperlinearConvergenceTo_stepRatio_tendsto_one
      A.x h.xStar h_qsuper h_noHit
  have hHalfStep :
      ∀ᶠ k in atTop, (1 / 2 : ℝ) < ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖ := by
    -- One tail inequality makes the step strictly positive.
    exact hStepRatio.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
  have hDoubleStep :
      ∀ᶠ k in atTop, ‖A.x (k + 1) - A.x k‖ / ‖A.x k - h.xStar‖ < 2 := by
    -- The reciprocal lower bound used in `(5.4.14)` comes from the same step-ratio limit.
    exact hStepRatio.eventually (Iio_mem_nhds (by norm_num : (1 : ℝ) < 2))
  have hNearCurrent :
      ∀ᶠ k in atTop, ‖A.x k - h.xStar‖ < ε := by
    exact hErrTendsto.eventually (Iio_mem_nhds hε_pos)
  have hSourceDefect :
      Tendsto
        (fun k ↦
          ‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
            ‖A.x (k + 1) - A.x k‖)
        atTop
        (nhds 0) :=
    sourceDefectRatio_tendsto_zero_of_root_qsuper
      F h h_map_xStar A hx h_qsuper h_noHit
  have hAlphaDiffNonneg :
      ∀ᶠ k in atTop, 0 ≤ |A.α k - 1| := by
    exact Eventually.of_forall fun k ↦ abs_nonneg _
  have hAlphaDiffBound :
      ∀ᶠ k in atTop,
        |A.α k - 1| ≤
          (2 / cLower) *
            (‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
                ‖A.x (k + 1) - A.x k‖ +
              quasiNewtonSecantErrorRatio F h.xStar A.B A.x k) := by
    filter_upwards [hNearCurrent, hHalfStep, hDoubleStep, h_noHit] with
      k hkNear hkHalf hkDouble hkNe
    let step := A.x (k + 1) - A.x k
    let sourceVec := -F (A.x k) - (fderiv ℝ F h.xStar) step
    let secantVec := (A.B k - fderiv ℝ F h.xStar) step
    have hkErrPos : 0 < ‖A.x k - h.xStar‖ := by
      exact norm_pos_iff.mpr (sub_ne_zero.mpr hkNe)
    have hkStepPos : 0 < ‖step‖ := by
      have hkStepLower : (1 / 2 : ℝ) * ‖A.x k - h.xStar‖ < ‖step‖ := by
        exact (lt_div_iff₀ hkErrPos).1 hkHalf
      nlinarith [hkStepLower]
    have hkStepUpper :
        ‖step‖ < 2 * ‖A.x k - h.xStar‖ := by
      exact (div_lt_iff₀ hkErrPos).1 hkDouble
    have hkErrOverStep :
        (1 / 2 : ℝ) < ‖A.x k - h.xStar‖ / ‖step‖ := by
      refine (lt_div_iff₀ hkStepPos).2 ?_
      nlinarith [hkStepUpper]
    have hkLowerImage :
        cLower * ‖A.x k - h.xStar‖ ≤ ‖F (A.x k)‖ :=
      (hBounds (y := A.x k) (A.iterates_mem k) (le_of_lt hkNear)).1
    have hDiff :
        sourceVec - secantVec = (A.α k - 1) • F (A.x k) := by
      have hStepMap : (A.B k) step = -(A.α k) • F (A.x k) := by
        simpa [step] using map_step_eq_neg_stepsize_smul_image F A k
      calc
        sourceVec - secantVec
            = -F (A.x k) + A.α k • F (A.x k) := by
                dsimp [sourceVec, secantVec]
                rw [show (A.B k - fderiv ℝ F h.xStar) step =
                  (A.B k) step - (fderiv ℝ F h.xStar) step by rfl]
                rw [hStepMap]
                simp
        _ = (A.α k - 1) • F (A.x k) := by
              simp [sub_eq_add_neg, add_smul, one_smul, add_comm]
    have hNumLe :
        ‖(A.α k - 1) • F (A.x k)‖ ≤ ‖sourceVec‖ + ‖secantVec‖ := by
      calc
        ‖(A.α k - 1) • F (A.x k)‖ = ‖sourceVec - secantVec‖ := by rw [← hDiff]
        _ ≤ ‖sourceVec‖ + ‖secantVec‖ := norm_sub_le _ _
    have hDivLe :
        ‖(A.α k - 1) • F (A.x k)‖ / ‖step‖ ≤
          ‖sourceVec‖ / ‖step‖ + ‖secantVec‖ / ‖step‖ := by
      calc
        ‖(A.α k - 1) • F (A.x k)‖ / ‖step‖
            ≤ (‖sourceVec‖ + ‖secantVec‖) / ‖step‖ := by
              exact div_le_div_of_nonneg_right hNumLe (le_of_lt hkStepPos)
        _ = ‖sourceVec‖ / ‖step‖ + ‖secantVec‖ / ‖step‖ := by
              rw [add_div]
    have hkLowerDiv :
        (cLower * ‖A.x k - h.xStar‖) / ‖step‖ ≤ ‖F (A.x k)‖ / ‖step‖ := by
      exact div_le_div_of_nonneg_right hkLowerImage (le_of_lt hkStepPos)
    have hkScaledLower :
        |A.α k - 1| * ((cLower * ‖A.x k - h.xStar‖) / ‖step‖) ≤
          ‖(A.α k - 1) • F (A.x k)‖ / ‖step‖ := by
      have hmul :=
        mul_le_mul_of_nonneg_left hkLowerDiv (abs_nonneg (A.α k - 1))
      simpa [norm_smul, Real.norm_eq_abs, mul_div_assoc, mul_left_comm, mul_assoc] using hmul
    have hkHalfLower :
        (cLower / 2) * |A.α k - 1| ≤
          |A.α k - 1| * ((cLower * ‖A.x k - h.xStar‖) / ‖step‖) := by
      have hRatio :
          cLower / 2 ≤ (cLower * ‖A.x k - h.xStar‖) / ‖step‖ := by
        have hmul :=
          mul_le_mul_of_nonneg_left (le_of_lt hkErrOverStep) (le_of_lt hcLower_pos)
        have : cLower * (1 / 2 : ℝ) ≤ cLower * (‖A.x k - h.xStar‖ / ‖step‖) := by
          simpa [mul_assoc, mul_left_comm, mul_comm] using hmul
        simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
      simpa [mul_comm, mul_left_comm, mul_assoc] using
        mul_le_mul_of_nonneg_right hRatio (abs_nonneg (A.α k - 1))
    have hkMain :
        (cLower / 2) * |A.α k - 1| ≤
          ‖sourceVec‖ / ‖step‖ + ‖secantVec‖ / ‖step‖ := by
      exact le_trans hkHalfLower (le_trans hkScaledLower hDivLe)
    have hkSolve :
        |A.α k - 1| ≤
          (2 / cLower) * (‖sourceVec‖ / ‖step‖ + ‖secantVec‖ / ‖step‖) := by
      have hcHalfPos : 0 < cLower / 2 := by positivity
      have hkDiv :
          |A.α k - 1| ≤ (‖sourceVec‖ / ‖step‖ + ‖secantVec‖ / ‖step‖) / (cLower / 2) :=
        (le_div_iff₀ hcHalfPos).2 <| by
          simpa [mul_comm] using hkMain
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hkDiv
    simpa [sourceVec, secantVec, step, quasiNewtonSecantErrorRatio_apply] using hkSolve
  have hMajorTendsto :
      Tendsto
        (fun k ↦
          (2 / cLower) *
            (‖-F (A.x k) - (fderiv ℝ F h.xStar) (A.x (k + 1) - A.x k)‖ /
                ‖A.x (k + 1) - A.x k‖ +
              quasiNewtonSecantErrorRatio F h.xStar A.B A.x k))
        atTop
        (nhds 0) := by
    -- The source-defect ratio and the raw secant ratio both vanish on the rooted superlinear tail.
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      (tendsto_const_nhds :
        Tendsto (fun _ : ℕ ↦ 2 / cLower) atTop (nhds (2 / cLower))).mul
        (hSourceDefect.add h_secantError)
  have hAlphaDiffTendsto :
      Tendsto (fun k ↦ |A.α k - 1|) atTop (nhds 0) := by
    exact squeeze_zero' hAlphaDiffNonneg hAlphaDiffBound hMajorTendsto
  -- Convert the absolute-difference limit into the requested scalar limit `A.α k → 1`.
  simpa [Real.norm_eq_abs, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
    (tendsto_iff_norm_sub_tendsto_zero.2 hAlphaDiffTendsto)

/-- Helper for Chapter05 Theorem 5.4.4: if the raw secant condition holds and the step sizes
converge to `1`, then the residuals converge to `0`, hence `F h.xStar = 0`. -/
lemma root_of_stepsizes_tendsto_one_rawSecant
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_stepsizes : Tendsto A.α atTop (nhds 1)) :
    F h.xStar = 0 := by
  let step : ℕ → QuasiNewtonPoint n := fun k ↦ A.x (k + 1) - A.x k
  let DF := fderiv ℝ F h.xStar
  have hStepTendsto :
      Tendsto step atTop (nhds 0) := by
    -- Consecutive iterate differences vanish because both endpoints converge to `xStar`.
    have hNext :
        Tendsto (fun k ↦ A.x (k + 1)) atTop (nhds h.xStar) := by
      convert hx.comp (Filter.tendsto_add_atTop_nat 1) using 1
      ext k
      simp [Function.comp]
    simpa [step] using hNext.sub hx
  have hDerivStepTendsto :
      Tendsto (fun k ↦ DF (step k)) atTop (nhds 0) := by
    -- A continuous linear map preserves the vanishing step limit.
    convert (DF.continuous.tendsto 0).comp hStepTendsto using 1
    · ext k
      rfl
    · simp
  have hSecantNumTendsto :
      Tendsto (fun k ↦ ‖(A.B k - DF) (step k)‖) atTop (nhds 0) := by
    have hMulTendsto :
        Tendsto
          (fun k ↦ quasiNewtonSecantErrorRatio F h.xStar A.B A.x k * ‖step k‖)
          atTop
          (nhds 0) := by
      -- Multiply the vanishing secant ratio by the vanishing step norm.
      simpa [step] using h_secantError.mul hStepTendsto.norm
    have hEq :
        (fun k ↦ quasiNewtonSecantErrorRatio F h.xStar A.B A.x k * ‖step k‖) =
          fun k ↦ ‖(A.B k - DF) (step k)‖ := by
      funext k
      by_cases hStepZero : step k = 0
      · simp [quasiNewtonSecantErrorRatio_apply, step, hStepZero]
      · have hStepNormNe : ‖step k‖ ≠ 0 := norm_ne_zero_iff.mpr hStepZero
        calc
          quasiNewtonSecantErrorRatio F h.xStar A.B A.x k * ‖step k‖
              = (‖(A.B k - DF) (step k)‖ / ‖step k‖) * ‖step k‖ := by
                  rw [quasiNewtonSecantErrorRatio_apply]
          _ = ‖(A.B k - DF) (step k)‖ := by
                field_simp [hStepNormNe]
    simpa [hEq] using hMulTendsto
  have hSecantVecTendsto :
      Tendsto (fun k ↦ (A.B k - DF) (step k)) atTop (nhds 0) := by
    -- Vanishing norms are equivalent to convergence to `0` for the secant-defect vector itself.
    refine (tendsto_iff_norm_sub_tendsto_zero).2 ?_
    simpa using hSecantNumTendsto
  have hBStepTendsto :
      Tendsto (fun k ↦ A.B k (step k)) atTop (nhds 0) := by
    -- The raw secant vector is the sum of the derivative part and the secant defect.
    simpa [DF, step, map_sub, sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using
      hSecantVecTendsto.add hDerivStepTendsto
  have hScaledResidualTendsto :
      Tendsto (fun k ↦ -(A.α k) • F (A.x k)) atTop (nhds 0) := by
    -- The update identity rewrites the image of the actual step under `A.B`.
    refine Tendsto.congr' ?_ hBStepTendsto
    exact Eventually.of_forall fun k ↦ map_step_eq_neg_stepsize_smul_image F A k
  have hAlphaNonzero :
      ∀ᶠ k in atTop, A.α k ≠ 0 := by
    -- Any neighborhood of `1` contained in `(0, ∞)` yields a denominator-safe tail.
    have hPos :
        ∀ᶠ k in atTop, 0 < A.α k := by
      exact h_stepsizes.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [hPos] with k hk
    exact hk.ne'
  have hInvStepsizes :
      Tendsto (fun k ↦ (A.α k)⁻¹) atTop (nhds 1) := by
    simpa using Tendsto.inv₀ h_stepsizes (by norm_num : (1 : ℝ) ≠ 0)
  have hResidualTendsto :
      Tendsto (fun k ↦ F (A.x k)) atTop (nhds 0) := by
    -- On the nonzero tail, divide out the step-size factor from the scaled residual.
    have hScaledEq :
        (fun k ↦ F (A.x k)) =ᶠ[atTop]
          fun k ↦ -((A.α k)⁻¹) • (-(A.α k) • F (A.x k)) := by
      filter_upwards [hAlphaNonzero] with k hk
      simp [hk, smul_smul, inv_mul_cancel₀, one_smul]
    have hScaledRight :
        Tendsto (fun k ↦ -((A.α k)⁻¹) • (-(A.α k) • F (A.x k))) atTop (nhds 0) := by
      have hCoeff :
          Tendsto (fun k ↦ -((A.α k)⁻¹)) atTop (nhds (-1 : ℝ)) := by
        simpa using hInvStepsizes.neg
      simpa using hCoeff.smul hScaledResidualTendsto
    exact Tendsto.congr' hScaledEq.symm hScaledRight
  have hContAt : ContinuousAt F h.xStar := by
    -- `ContDiffOn` on the open domain gives continuity at the limit point.
    exact h.contDiffOn.continuousOn.continuousAt (h.open_domain.mem_nhds h.xStar_mem)
  have hImageTendsto :
      Tendsto (fun k ↦ F (A.x k)) atTop (nhds (F h.xStar)) := by
    exact hContAt.tendsto.comp hx
  -- The continuous image limit matches the residual limit, so the limit value is zero.
  exact (tendsto_nhds_unique hResidualTendsto hImageTendsto).symm

/-- Helper for Chapter05 Theorem 5.4.4: on any tail where the step sizes stay nonzero, rescaling
`A.B` by `A.α⁻¹` converts the raw scaled secant defect into the ordinary Chapter 5 secant defect
for the shifted run. -/
lemma tailScaledSecantRatio_le_raw_plus_inverseCorrection
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (N k : ℕ) :
    quasiNewtonSecantErrorRatio F h.xStar
        (fun j ↦ (A.α (N + j))⁻¹ • A.B (N + j))
        (fun j ↦ A.x (N + j))
        k
      ≤
        |(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k) +
          |(A.α (N + k))⁻¹ - 1| * ‖fderiv ℝ F h.xStar‖ := by
  let DF := fderiv ℝ F h.xStar
  let step := A.x (N + k + 1) - A.x (N + k)
  by_cases hStep : step = 0
  · -- If the shifted step vanishes, both secant ratios are definitionally zero and only the
    -- nonnegative correction term remains.
    have hStep' : A.x (N + (k + 1)) - A.x (N + k) = 0 := by
      simpa [step, Nat.add_assoc] using hStep
    have hCorrectionNonneg :
        0 ≤ |(A.α (N + k))⁻¹ - 1| * ‖fderiv ℝ F h.xStar‖ := by
      exact mul_nonneg (abs_nonneg _) (norm_nonneg _)
    simpa [quasiNewtonSecantErrorRatio_apply, hStep', Nat.add_assoc] using hCorrectionNonneg
  · -- Otherwise, split the transformed numerator into the raw secant part and the inverse-step
    -- correction term, then divide by the positive step norm.
    have hStepPos : 0 < ‖step‖ := norm_pos_iff.mpr hStep
    have hCorrection :
        (A.α (N + k))⁻¹ • DF step - DF step =
          ((A.α (N + k))⁻¹ - 1) • DF step := by
      rw [sub_eq_add_neg, ← neg_one_smul ℝ (DF step), ← add_smul]
      simp [sub_eq_add_neg]
    have hDecomp :
        (((A.α (N + k))⁻¹ • A.B (N + k)) - DF) step =
          (A.α (N + k))⁻¹ • ((A.B (N + k) - DF) step) +
            ((A.α (N + k))⁻¹ - 1) • DF step := by
      calc
        (((A.α (N + k))⁻¹ • A.B (N + k)) - DF) step
            = (A.α (N + k))⁻¹ • A.B (N + k) step - DF step := by
                simp [sub_eq_add_neg]
        _ =
            ((A.α (N + k))⁻¹ • A.B (N + k) step -
                (A.α (N + k))⁻¹ • DF step) +
              ((A.α (N + k))⁻¹ • DF step - DF step) := by
                abel
        _ =
            (A.α (N + k))⁻¹ • ((A.B (N + k) - DF) step) +
              ((A.α (N + k))⁻¹ - 1) • DF step := by
                rw [← smul_sub]
                rw [show A.B (N + k) step - DF step = (A.B (N + k) - DF) step by rfl]
                rw [hCorrection]
    have hNumLe :
        ‖(((A.α (N + k))⁻¹ • A.B (N + k)) - DF) step‖
          ≤
            |(A.α (N + k))⁻¹| * ‖(A.B (N + k) - DF) step‖ +
              |(A.α (N + k))⁻¹ - 1| * ‖DF step‖ := by
      calc
        ‖(((A.α (N + k))⁻¹ • A.B (N + k)) - DF) step‖
            =
              ‖(A.α (N + k))⁻¹ • ((A.B (N + k) - DF) step) +
                  ((A.α (N + k))⁻¹ - 1) • DF step‖ := by
                    rw [hDecomp]
        _ ≤
            ‖(A.α (N + k))⁻¹ • ((A.B (N + k) - DF) step)‖ +
              ‖((A.α (N + k))⁻¹ - 1) • DF step‖ := by
                exact norm_add_le _ _
        _ =
            |(A.α (N + k))⁻¹| * ‖(A.B (N + k) - DF) step‖ +
              |(A.α (N + k))⁻¹ - 1| * ‖DF step‖ := by
                simp [norm_smul]
    have hDfRatioLe : ‖DF step‖ / ‖step‖ ≤ ‖DF‖ := by
      exact (div_le_iff₀ hStepPos).2 (ContinuousLinearMap.le_opNorm DF step)
    have hRawEq :
        ‖(A.B (N + k) - DF) step‖ / ‖step‖ =
          quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k) := by
      simp [quasiNewtonSecantErrorRatio_apply, step, DF, Nat.add_assoc]
    have hCorrectionLe :
        |(A.α (N + k))⁻¹ - 1| * (‖DF step‖ / ‖step‖) ≤
          |(A.α (N + k))⁻¹ - 1| * ‖DF‖ := by
      exact mul_le_mul_of_nonneg_left hDfRatioLe (abs_nonneg _)
    calc
      quasiNewtonSecantErrorRatio F h.xStar
          (fun j ↦ (A.α (N + j))⁻¹ • A.B (N + j))
          (fun j ↦ A.x (N + j))
          k
          =
            ‖(((A.α (N + k))⁻¹ • A.B (N + k)) - DF) step‖ / ‖step‖ := by
              simp [quasiNewtonSecantErrorRatio_apply, step, DF, Nat.add_assoc]
      _ ≤
          (|(A.α (N + k))⁻¹| * ‖(A.B (N + k) - DF) step‖ +
              |(A.α (N + k))⁻¹ - 1| * ‖DF step‖) / ‖step‖ := by
            exact div_le_div_of_nonneg_right hNumLe (le_of_lt hStepPos)
      _ =
          |(A.α (N + k))⁻¹| * (‖(A.B (N + k) - DF) step‖ / ‖step‖) +
            |(A.α (N + k))⁻¹ - 1| * (‖DF step‖ / ‖step‖) := by
              rw [add_div, mul_div_assoc, mul_div_assoc]
      _ ≤
          |(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k) +
            |(A.α (N + k))⁻¹ - 1| * ‖DF‖ := by
              rw [hRawEq]
              simpa [add_comm, add_left_comm, add_assoc] using
                add_le_add_left hCorrectionLe
                  (|(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k))

/-- Helper for Chapter05 Theorem 5.4.4: a `Q`-superlinear tail already forces the original
sequence to be `Q`-superlinear. -/
lemma hasQSuperlinearConvergenceTo_of_natShift
    {x : ℕ → QuasiNewtonPoint n} {xStar : QuasiNewtonPoint n}
    (N : ℕ)
    (hShift : HasQSuperlinearConvergenceTo (fun k ↦ x (N + k)) xStar) :
    HasQSuperlinearConvergenceTo x xStar := by
  rw [hasQSuperlinearConvergenceTo_iff] at hShift ⊢
  refine ⟨?_, ?_⟩
  · -- A finite prefix does not change the limit of the iterate sequence.
    have hShiftTendsto :
        Tendsto (fun k : ℕ ↦ x (k + N)) atTop (nhds xStar) := by
      simpa [Nat.add_comm] using hShift.1
    exact (Filter.tendsto_add_atTop_iff_nat N).1 hShiftTendsto
  · -- The same tail transport pulls the `Q`-error ratio limit back to the original run.
    have hShiftRatioTail :
        Tendsto (qErrorRatio (fun k ↦ x (N + k)) xStar 1) atTop (nhds 0) := hShift.2
    have hShiftRatio :
        Tendsto (fun k ↦ qErrorRatio x xStar 1 (N + k)) atTop (nhds 0) := by
      convert hShiftRatioTail using 1
      ext k
      simp only [qErrorRatio_apply, Nat.add_assoc]
    exact (Filter.tendsto_add_atTop_iff_nat N).1 <| by
      simpa [Nat.add_comm] using hShiftRatio

/-- Helper for Chapter05 Theorem 5.4.4: on any tail where the step sizes stay nonzero, rescaling
`A.B` by `A.α⁻¹` converts the raw scaled secant defect into the ordinary Chapter 5 secant defect
for the shifted run. -/
lemma tailScaledSecantError_tendsto_zero_of_root_stepsizes
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_stepsizes : Tendsto A.α atTop (nhds 1))
    (N : ℕ) :
    Tendsto
      (quasiNewtonSecantErrorRatio F h.xStar
        (fun k ↦ (A.α (N + k))⁻¹ • A.B (N + k))
        (fun k ↦ A.x (N + k)))
      atTop
      (nhds 0) := by
  let DF := fderiv ℝ F h.xStar
  have hSecantNonneg :
      ∀ᶠ k in atTop,
        0 ≤
          quasiNewtonSecantErrorRatio F h.xStar
            (fun j ↦ (A.α (N + j))⁻¹ • A.B (N + j))
            (fun j ↦ A.x (N + j))
            k := by
    exact Eventually.of_forall fun k ↦ by
      rw [quasiNewtonSecantErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hRawTail :
      Tendsto (fun k ↦ quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k))
        atTop
        (nhds 0) := by
    have hRawTail' :
        Tendsto (fun k ↦ quasiNewtonSecantErrorRatio F h.xStar A.B A.x (k + N))
          atTop
          (nhds 0) := by
      exact (Filter.tendsto_add_atTop_iff_nat N).2 h_secantError
    simpa [Nat.add_comm] using hRawTail'
  have hInvTail :
      Tendsto (fun k ↦ (A.α (N + k))⁻¹) atTop (nhds 1) := by
    have hInv :
        Tendsto (fun k ↦ (A.α k)⁻¹) atTop (nhds 1) := by
      simpa using Tendsto.inv₀ h_stepsizes (by norm_num : (1 : ℝ) ≠ 0)
    have hInvTail' : Tendsto (fun k ↦ (A.α (k + N))⁻¹) atTop (nhds 1) := by
      exact (Filter.tendsto_add_atTop_iff_nat N).2 hInv
    simpa [Nat.add_comm] using hInvTail'
  have hInvAbs :
      Tendsto (fun k ↦ |(A.α (N + k))⁻¹|) atTop (nhds 1) := by
    simpa [Real.norm_eq_abs] using hInvTail.norm
  have hInvDiffAbs :
      Tendsto (fun k ↦ |(A.α (N + k))⁻¹ - 1|) atTop (nhds 0) := by
    simpa [Real.norm_eq_abs] using (tendsto_iff_norm_sub_tendsto_zero.1 hInvTail)
  have hRawMajor :
      Tendsto
        (fun k ↦
          |(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k))
        atTop
        (nhds 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using hInvAbs.mul hRawTail
  have hCorrection :
      Tendsto (fun k ↦ |(A.α (N + k))⁻¹ - 1| * ‖DF‖) atTop (nhds 0) := by
    simpa [mul_assoc, mul_left_comm, mul_comm] using
      hInvDiffAbs.mul
        (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ ‖DF‖) atTop (nhds ‖DF‖))
  have hSecantBound :
      ∀ᶠ k in atTop,
        quasiNewtonSecantErrorRatio F h.xStar
            (fun j ↦ (A.α (N + j))⁻¹ • A.B (N + j))
            (fun j ↦ A.x (N + j))
            k
          ≤
            |(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k) +
              |(A.α (N + k))⁻¹ - 1| * ‖DF‖ := by
    exact Eventually.of_forall fun k ↦
      tailScaledSecantRatio_le_raw_plus_inverseCorrection F h A N k
  have hMajorTendsto :
      Tendsto
        (fun k ↦
          |(A.α (N + k))⁻¹| * quasiNewtonSecantErrorRatio F h.xStar A.B A.x (N + k) +
            |(A.α (N + k))⁻¹ - 1| * ‖DF‖)
        atTop
        (nhds 0) := by
    simpa using hRawMajor.add hCorrection
  -- Squeeze the transformed tail secant ratio between `0` and the transported majorant.
  exact squeeze_zero' hSecantNonneg hSecantBound hMajorTendsto

/-- Chapter05 Theorem 5.4.4 (1): if the scaled quasi-Newton iterates `A.x` converge to `h.xStar`
and the Chapter 5 secant condition `(5.4.4)` holds, then the source sufficiency direction says
that `A.α ⟶ 1` forces both `Q`-superlinear convergence to `h.xStar` and the root condition
`F h.xStar = 0`. -/
theorem quasiNewton_superlinear_of_secantErrorRatio_tendsto_zero
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_stepsizes : Tendsto A.α atTop (nhds 1)) :
    HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0 := by
  -- Route correction: instead of transporting the rescaled secant limit directly in the final
  -- theorem, first move to a nonzero-`α` tail, prove the ordinary tail secant condition there,
  -- and only then shift the `Q`-superlinear conclusion back to the original run.
  have h_root : F h.xStar = 0 := by
    exact root_of_stepsizes_tendsto_one_rawSecant F h A hx h_secantError h_stepsizes
  let hStrong := h.toHasQuasiNewtonLocalConvergenceAssumptions h_root
  have hAlphaPos :
      ∀ᶠ k in atTop, 0 < A.α k := by
    exact h_stepsizes.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  rcases Filter.eventually_atTop.1 hAlphaPos with ⟨N, hN⟩
  have hα_ne : ∀ k : ℕ, A.α (N + k) ≠ 0 := by
    intro k
    exact (hN (N + k) (Nat.le_add_right N k)).ne'
  let xTail : ℕ → QuasiNewtonPoint n := fun k ↦ A.x (N + k)
  let BTail : ℕ → QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n :=
    fun k ↦ (A.α (N + k))⁻¹ • A.B (N + k)
  have hBTailLeft :
      ∀ k : ℕ,
        BTail k ∘L (A.α (N + k) • A.BInv (N + k)) =
          ContinuousLinearMap.id ℝ (QuasiNewtonPoint n) := by
    intro k
    -- The scalar rescaling cancels on the nonzero tail, leaving the stored right inverse.
    ext x i
    simpa [BTail, hα_ne k, smul_smul] using
      congrArg (fun y : QuasiNewtonPoint n ↦ y i) (A.rightInverse (N + k) x)
  have hBTailRight :
      ∀ k : ℕ,
        (A.α (N + k) • A.BInv (N + k)) ∘L BTail k =
          ContinuousLinearMap.id ℝ (QuasiNewtonPoint n) := by
    intro k
    -- The same cancellation on the other side recovers the stored left inverse.
    ext x i
    simpa [BTail, hα_ne k, smul_smul] using
      congrArg (fun y : QuasiNewtonPoint n ↦ y i) (A.leftInverse (N + k) x)
  have hBTailInvertible : ∀ k : ℕ, (BTail k).IsInvertible := by
    intro k
    exact ContinuousLinearMap.IsInvertible.of_inverse (hBTailLeft k) (hBTailRight k)
  have hBTailInverse :
      ∀ k : ℕ, (BTail k).inverse = A.α (N + k) • A.BInv (N + k) := by
    intro k
    exact ContinuousLinearMap.inverse_eq (hBTailLeft k) (hBTailRight k)
  have hxTail : Tendsto xTail atTop (nhds h.xStar) := by
    -- A finite prefix removal preserves the convergence of the iterate sequence.
    simpa [xTail, Nat.add_comm] using (Filter.tendsto_add_atTop_iff_nat N).2 hx
  have hTailUpdate :
      ∀ k : ℕ, xTail (k + 1) = xTail k - (BTail k).inverse (F (xTail k)) := by
    intro k
    -- The shifted scaled update becomes the ordinary quasi-Newton update after rewriting the
    -- inverse of the rescaled tail operator.
    simpa [xTail, BTail, Nat.add_assoc, hBTailInverse k] using A.update (N + k)
  have hTailMem : ∀ k : ℕ, xTail k ∈ D := by
    intro k
    simpa [xTail] using A.iterates_mem (N + k)
  have hTailSecant :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar BTail xTail) atTop (nhds 0) := by
    exact tailScaledSecantError_tendsto_zero_of_root_stepsizes
      F h A h_secantError h_stepsizes N
  have hTailQSuper : HasQSuperlinearConvergenceTo xTail h.xStar := by
    -- Theorem 5.4.3 applies verbatim to the unit-step tail once the rescaled secant ratio
    -- tends to zero.
    exact
      (quasiNewton_superlinear_iff_secantErrorRatio_tendsto_zero F hStrong BTail xTail
        hBTailInvertible hTailUpdate hTailMem hxTail).2 hTailSecant
  exact ⟨hasQSuperlinearConvergenceTo_of_natShift N hTailQSuper, h_root⟩

/-- Helper for Chapter05 Theorem 5.4.4 (1): under the same source sufficiency hypotheses, the
limit point `h.xStar` is a zero of `F`. -/
theorem quasiNewton_zero_of_secantErrorRatio_tendsto_zero
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_stepsizes : Tendsto A.α atTop (nhds 1)) :
    F h.xStar = 0 := by
  -- The zero conclusion is the second projection of the source sufficiency theorem.
  exact (quasiNewton_superlinear_of_secantErrorRatio_tendsto_zero
    F h A hx h_secantError h_stepsizes).2

/-- Helper for Chapter05 Theorem 5.4.4 (2): once the scaled quasi-Newton run is already known to
converge `Q`-superlinearly to `h.xStar`, the raw Chapter 5 secant condition `(5.4.4)` together
with the minimal denominator-safe no-hit tail gives the source step-size equivalence
`F h.xStar = 0 ↔ A.α ⟶ 1`. -/
theorem quasiNewton_zero_iff_stepsizes_tendsto_one_of_qsuper
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_qsuper : HasQSuperlinearConvergenceTo A.x h.xStar)
    (h_noHit : ∀ᶠ k in atTop, A.x k ≠ h.xStar) :
    F h.xStar = 0 ↔ Tendsto A.α atTop (nhds 1) := by
  constructor
  · intro h_map_xStar
    -- Under the root hypothesis, compare the raw secant defect with the source defect and then
    -- use the local residual lower bound near `xStar` to force `A.α k → 1`.
    exact stepsizes_tendsto_one_of_root_qsuper_rawSecant
      F h h_map_xStar A hx h_secantError h_qsuper h_noHit
  · intro h_stepsizes
    -- Conversely, the raw secant defect and the update identity force `F (A.x k) → 0`, so
    -- continuity passes the limit to `F h.xStar`.
    exact root_of_stepsizes_tendsto_one_rawSecant F h A hx h_secantError h_stepsizes

/-- Chapter05 Theorem 5.4.4 (2): under the denominator-safe Chapter 5 secant condition `(5.4.4)`,
the source equivalence is `(HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) ↔
 A.α ⟶ 1`. The denominator-safe owner bundles the eventual no-hit side condition needed by the
source step-ratio argument. -/
theorem quasiNewton_zero_iff_stepsizes_tendsto_one
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secant : HasDenominatorSafeSecantCondition F h.xStar A) :
    (HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) ↔
      Tendsto A.α atTop (nhds 1) := by
  constructor
  · intro h_qsuper_zero
    -- The necessity direction is exactly the rooted `Q`-superlinear implication above.
    exact (quasiNewton_zero_iff_stepsizes_tendsto_one_of_qsuper
      F h A hx h_secant.secantError h_qsuper_zero.1 h_secant.eventually_ne).mp h_qsuper_zero.2
  · intro h_stepsizes
    -- The sufficiency direction is the pair-valued theorem from the raw secant condition.
    exact quasiNewton_superlinear_of_secantErrorRatio_tendsto_zero
      F h A hx h_secant.secantError h_stepsizes

/-- Helper for Chapter05 Theorem 5.4.4: under the denominator-safe secant owner, the source
direction `HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0 → A.α ⟶ 1`
is available as a separate bridge. -/
theorem quasiNewton_stepsizes_tendsto_one_of_qsuper_and_zero
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secant : HasDenominatorSafeSecantCondition F h.xStar A)
    (h_qsuper_zero : HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) :
    Tendsto A.α atTop (nhds 1) := by
  exact
    (quasiNewton_zero_iff_stepsizes_tendsto_one_of_qsuper
      F h A hx h_secant.secantError h_qsuper_zero.1 h_secant.eventually_ne).mp
      h_qsuper_zero.2

namespace HasDenominatorSafeSecantCondition

/-- Helper for Chapter05 Theorem 5.4.4 (2): the bundled denominator-safe secant owner can be
reconstructed from the raw Chapter 5 secant-error limit together with explicit eventual no-hit
evidence, so stronger downstream layers can migrate to the repaired source-facing clause without
changing its semantics. -/
theorem zero_iff_stepsizes_tendsto_one
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secantError :
      Tendsto (quasiNewtonSecantErrorRatio F h.xStar A.B A.x) atTop (nhds 0))
    (h_noHit : ∀ᶠ k in atTop, A.x k ≠ h.xStar) :
    (HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) ↔
      Tendsto A.α atTop (nhds 1) := by
  exact quasiNewton_zero_iff_stepsizes_tendsto_one
    F h A hx ⟨h_secantError, h_noHit⟩

/-- Helper for Chapter05 Theorem 5.4.4: the item-local denominator-safe secant owner packages the
raw secant-error limit together with the no-hit tail used by the implication
`HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0 → Tendsto A.α atTop (nhds 1)`. -/
theorem stepsizes_tendsto_one_of_qsuper_and_zero
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secant : HasDenominatorSafeSecantCondition F h.xStar A)
    (h_qsuper_zero : HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0) :
    Tendsto A.α atTop (nhds 1) := by
  exact quasiNewton_stepsizes_tendsto_one_of_qsuper_and_zero
    F h A hx h_secant h_qsuper_zero

/-- Bundled source-facing bridge for Chapter05 Theorem 5.4.4: the denominator-safe secant owner
packages the raw secant-error limit and no-hit tail, so the source forward implication can be
recovered from the repaired public clauses without unpacking the bundle. -/
theorem qsuper_and_zero_of_stepsizes_tendsto_one
    {D : Set (QuasiNewtonPoint n)}
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n)
    (h : HasScaledQuasiNewtonLocalAssumptions D F)
    (A : ScaledQuasiNewtonSetup F D)
    (hx : Tendsto A.x atTop (nhds h.xStar))
    (h_secant : HasDenominatorSafeSecantCondition F h.xStar A) :
    Tendsto A.α atTop (nhds 1) →
      HasQSuperlinearConvergenceTo A.x h.xStar ∧ F h.xStar = 0 := by
  intro h_stepsizes
  exact quasiNewton_superlinear_of_secantErrorRatio_tendsto_zero
    F h A hx h_secant.secantError h_stepsizes

end HasDenominatorSafeSecantCondition

end Chapter05Theorem544
