/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Corollary_5_4_11
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_17
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20.Convergence
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20.SmallStartWitness
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20.LocalContraction
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_6

noncomputable section

section Chapter05Theorem5420

open Filter
open scoped MatrixOrder
open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Operator" => Point →L[ℝ] Point


open Chapter05Theorem5420LocalContraction

/-- Helper for Theorem 5 4 20: the normalized DFP angle already lies in `Set.Icc 0 1`, so the
tail contraction estimates can use it as a bounded scalar without reopening the guarded
denominator. -/
private theorem dfpErrorAngle_mem_Icc_local
    (A B : MatrixN) (s : Point) :
    Chapter05Theorem5420LocalContraction.dfpErrorAngle A B s ∈ Set.Icc (0 : ℝ) 1 := by
  -- Reuse the earlier weighted-angle bound proved in the local contraction namespace.
  simpa using Chapter05Theorem5420LocalContraction.dfpErrorAngle_mem_Icc_local A B s

/-- Helper for Theorem 5 4 20: shrinking the one-third neighborhood witness yields a positive
radius on which the weighted secant coefficient `‖S⁻¹‖² * γ * σ` already lies in `Set.Icc 0 (1/3)`. -/
private theorem chooseOneThirdRadiusLocal
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    ∃ ρ > 0, ρ ≤ h.ε ∧
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
  let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
  let c : ℝ := c0 + 1
  rcases h_oneThird with ⟨ρ0, hρ0_pos, _hTail⟩
  have hc0_nonneg : 0 ≤ c0 := by
    positivity
  have hc_pos : 0 < c := by
    dsimp [c]
    linarith
  let ρ : ℝ := min ρ0 (min h.ε ((3 * c)⁻¹))
  have hρ_pos : 0 < ρ := by
    have hcut_pos : 0 < (3 * c)⁻¹ := by
      exact inv_pos.mpr (by positivity)
    dsimp [ρ]
    exact lt_min hρ0_pos (lt_min h.ε_pos hcut_pos)
  refine ⟨ρ, hρ_pos, ?_⟩
  constructor
  · -- Keep the chosen ball inside the distinguished `ε`-ball from the standing assumptions.
    dsimp [ρ]
    exact (min_le_right ρ0 (min h.ε ((3 * c)⁻¹))).trans (min_le_left h.ε ((3 * c)⁻¹))
  · intro x xNext hx hxNext
    have hsigma_lt : dfpSigma x xNext h.xStar < ρ := by
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxNextNorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      dsimp [dfpSigma]
      exact max_lt_iff.mpr ⟨hxnorm, hxNextNorm⟩
    have hρ_nonneg : 0 ≤ ρ := le_of_lt hρ_pos
    have hc0_le_c : c0 ≤ c := by
      dsimp [c]
      linarith
    have hσ_nonneg : 0 ≤ dfpSigma x xNext h.xStar := by
      dsimp [dfpSigma]
      positivity
    have hσ_le_ρ : dfpSigma x xNext h.xStar ≤ ρ := le_of_lt hsigma_lt
    have hρ_le_cut : ρ ≤ (3 * c)⁻¹ := by
      dsimp [ρ]
      exact (min_le_right ρ0 (min h.ε ((3 * c)⁻¹))).trans (min_le_right h.ε ((3 * c)⁻¹))
    have hupper_cut : c * ρ ≤ 1 / 3 := by
      have hmul :
          c * ρ ≤ c * ((3 * c)⁻¹) := by
        exact mul_le_mul_of_nonneg_left hρ_le_cut (le_of_lt hc_pos)
      have hcollapse : c * ((3 * c)⁻¹) = (1 / 3 : ℝ) := by
        field_simp [hc_pos.ne']
      exact hmul.trans_eq hcollapse
    have hupper :
        c0 * dfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ) := by
      calc
        c0 * dfpSigma x xNext h.xStar ≤ c0 * ρ := by
              exact mul_le_mul_of_nonneg_left hσ_le_ρ hc0_nonneg
        _ ≤ c * ρ := by
              exact mul_le_mul_of_nonneg_right hc0_le_c hρ_nonneg
        _ ≤ (1 / 3 : ℝ) := hupper_cut
    constructor
    · exact mul_nonneg hc0_nonneg hσ_nonneg
    · simpa [c0] using hupper

-- The next lemma is the fixed square-root transport from the weighted DFP defect scalar back to
-- the Chapter 5 Hessian secant-error ratio.
/-- Helper for Chapter05 Theorem 5.4.20: an invertible square-root coordinate change bounds the
original defect ratio by the weighted defect ratio up to the fixed factor `‖S‖²`. -/
lemma defectRatio_le_weightedRatio_of_isUnit_local
    (S : MatrixN)
    (hSunit : IsUnit S)
    (step defectOrig defectWeighted weightedStep : Point)
    (hWeightedStep : weightedStep = Matrix.toEuclideanLin S step)
    (hDefect : defectWeighted = Matrix.toEuclideanLin S⁻¹ defectOrig)
    (hStepNe : step ≠ 0)
    (hWeightedStepNe : weightedStep ≠ 0) :
    ‖defectOrig‖ / ‖step‖ ≤ ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := by
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hWeightedStepNormPos : 0 < ‖weightedStep‖ := norm_pos_iff.mpr hWeightedStepNe
  have hStepNormPos : 0 < ‖step‖ := norm_pos_iff.mpr hStepNe
  have hRecoverOrig :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ defectOrig) = defectOrig := by
    -- Recover the original defect by collapsing the fixed `S * S⁻¹` transport once.
    apply WithLp.ofLp_injective
    have hmul :
        (S * S⁻¹).mulVec defectOrig.ofLp =
          (1 : MatrixN).mulVec defectOrig.ofLp := by
      simpa using
        congrArg
          (fun M : MatrixN ↦ M.mulVec defectOrig.ofLp)
          (Matrix.mul_nonsing_inv_cancel_right
            (A := S)
            (B := (1 : MatrixN))
            hSdet)
    simpa [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]
      using hmul
  have hNum :
      ‖defectOrig‖ ≤ ‖S‖ * ‖defectWeighted‖ := by
    -- Transport the numerator to weighted coordinates and bound it by the operator norm of `S`.
    calc
      ‖defectOrig‖ =
          ‖Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ defectOrig)‖ := by
            rw [hRecoverOrig]
      _ = ‖Matrix.toEuclideanLin S defectWeighted‖ := by
            rw [← hDefect]
      _ ≤ ‖S‖ * ‖defectWeighted‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S defectWeighted
  have hWeightedStepUpper :
      ‖weightedStep‖ ≤ ‖S‖ * ‖step‖ := by
    -- The weighted step is obtained from the original step by the same fixed coordinate change.
    rw [hWeightedStep]
    simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S step
  have hInvStep :
      ‖step‖⁻¹ ≤ ‖S‖ * ‖weightedStep‖⁻¹ := by
    have hDiv :
        ‖weightedStep‖ / ‖step‖ ≤ ‖S‖ := by
      exact (div_le_iff₀ hStepNormPos).2 hWeightedStepUpper
    calc
      ‖step‖⁻¹ = (‖weightedStep‖ / ‖step‖) * ‖weightedStep‖⁻¹ := by
            field_simp [hWeightedStepNormPos.ne']
      _ ≤ ‖S‖ * ‖weightedStep‖⁻¹ := by
            gcongr
  -- Combine the numerator and denominator transports to produce the fixed `‖S‖²` factor.
  calc
    ‖defectOrig‖ / ‖step‖ = ‖defectOrig‖ * ‖step‖⁻¹ := by rw [div_eq_mul_inv]
    _ ≤ (‖S‖ * ‖defectWeighted‖) * ‖step‖⁻¹ := by
          gcongr
    _ ≤ (‖S‖ * ‖defectWeighted‖) * (‖S‖ * ‖weightedStep‖⁻¹) := by
          have hS_nonneg : 0 ≤ ‖S‖ := by
            rw [← Matrix.l2_opNorm_toEuclideanCLM (S : MatrixN)]
            simpa using
              (((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) S)).opNorm_nonneg
          have hleft_nonneg : 0 ≤ ‖S‖ * ‖defectWeighted‖ := by
            exact mul_nonneg hS_nonneg (norm_nonneg defectWeighted)
          exact mul_le_mul_of_nonneg_left hInvStep hleft_nonneg
    _ = ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := by
          field_simp [div_eq_mul_inv, hWeightedStepNormPos.ne']


theorem DFPHessianRun.hessianSecantErrorRatio_le_sqrtWeightSq_mul_errorNorm_mul_angle
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k ≤
      ‖S‖ ^ (2 : ℕ) *
        (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h) (A.B k - dfpReferenceHessian h) *
          Chapter05Theorem5420LocalContraction.dfpErrorAngle
            (dfpReferenceHessian h) (A.B k) (A (k + 1) - A k)) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set step : Point := A.x (k + 1) - A.x k
  set weightedStep : Point := Matrix.toEuclideanLin S step
  set defectOrig : Point := Matrix.toEuclideanLin (A.B k - Gstar) step
  set Btilde : MatrixN := S⁻¹ * A.B k * S⁻¹
  set defectWeighted : Point := Matrix.toEuclideanLin (Btilde - 1) weightedStep
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Positive definiteness of the frozen Hessian makes its square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSq : S * S = Gstar := by
    -- The fixed square root squares back to the frozen Hessian `G*`.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating `G* = S * S` by `S⁻¹` collapses to the identity matrix.
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            simpa using
              (Matrix.mul_nonsing_inv_cancel_right (A := S) (B := (1 : MatrixN)) hSdet)
  have hStepNe : step ≠ 0 := by
    intro hstep
    have hcurv : 0 < dotProduct step (A.g (k + 1) - A.g k) := by
      simpa [step] using A.secant_curvature_pos k
    -- A zero step would force the secant-curvature pairing to vanish.
    simpa [hstep] using hcurv
  have hWeightedStepEq : weightedStep = Matrix.toEuclideanLin S step := by
    rfl
  have hDefectBase :
      Matrix.toEuclideanLin (Btilde - 1) weightedStep =
        Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (A.B k - Gstar) step) := by
    -- Package the original-to-weighted defect comparison once before applying the norm transport.
    simpa [Gstar, S, step, weightedStep, Btilde] using
      Chapter05Theorem5420LocalContraction.sqrtConjugatedDefect_transport_local
        (h := h)
        (A := A)
        (k := k)
  have hDefect :
      defectWeighted = Matrix.toEuclideanLin S⁻¹ defectOrig := by
    -- Re-express the transported defect through the local abbreviations used below.
    simpa [defectWeighted, defectOrig] using hDefectBase
  have hWeightedStepRecover :
      Matrix.toEuclideanLin S⁻¹ weightedStep = step := by
    -- The fixed square-root coordinates recover the original step.
    simpa [Gstar, S, step, weightedStep] using
      Chapter05Theorem5420LocalContraction.sqrtWeightedStep_recover_local
        (h := h) (A := A) (k := k)
  have hWeightedStepNe : weightedStep ≠ 0 := by
    intro hzero
    exact hStepNe <| by simpa [hzero] using hWeightedStepRecover.symm
  have hTransportBound :=
    defectRatio_le_weightedRatio_of_isUnit_local
      S
      hSunit
      step
      defectOrig
      defectWeighted
      weightedStep
      hWeightedStepEq
      hDefect
      hStepNe
      hWeightedStepNe
  have hRatioEq :
      quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k = ‖defectOrig‖ / ‖step‖ := by
    -- The Chapter 5 ratio is the defect ratio on the current step against the frozen Hessian.
    rw [quasiNewtonHessianSecantErrorRatio_apply]
    dsimp [defectOrig, step, Gstar, dfpReferenceHessian]
  by_cases hden :
      Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
          ‖weightedStep‖ =
        0
  · have hWeightedNormZero :
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) =
          0 := by
      rcases mul_eq_zero.mp hden with hnorm | hstepnorm
      · exact hnorm
      · exact False.elim <| hWeightedStepNe (norm_eq_zero.mp hstepnorm)
    have hWeightedMatrixZero :
        ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN) = 0 := by
      -- Compare the local Frobenius zero statement against the operator norm once to recover
      -- the zero matrix.
      have hFrobZero :
          ‖((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)‖_F = 0 := by
        simpa [Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm,
          Chapter05Theorem5420LocalContraction.dfpFrobeniusNorm] using hWeightedNormZero
      have hNormZero :
          ‖((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)‖ = 0 := by
        have hOpNonneg :
            0 ≤ ‖((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)‖ := by
          rw [← Matrix.l2_opNorm_toEuclideanCLM
            ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)]
          simpa using
            (Matrix.toEuclideanCLM
              ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)).opNorm_nonneg
        refine le_antisymm ?_ hOpNonneg
        calc
          ‖((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)‖
              ≤ ‖((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN)‖_F := by
                exact matrixL2OperatorNorm_le_matrixFrobeniusNorm _
          _ = 0 := hFrobZero
      exact norm_eq_zero.mp hNormZero
    have hBtildeSub :
        Btilde - 1 =
          ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN) := by
      calc
        Btilde - 1 = S⁻¹ * A.B k * S⁻¹ - S⁻¹ * Gstar * S⁻¹ := by
          rw [← hConjGstar]
        _ = S⁻¹ * (A.B k - Gstar) * S⁻¹ := by
              simp [Btilde, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul, Matrix.mul_assoc]
        _ = ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹)) : MatrixN) := by
              simp [S]
    have hBtildeMinusZero : Btilde - 1 = 0 := by
      rw [hBtildeSub, hWeightedMatrixZero]
    have hDefectWeightedZero : defectWeighted = 0 := by
      -- Once the weighted defect matrix vanishes, its action on the weighted step vanishes too.
      simp [defectWeighted, hBtildeMinusZero]
    calc
      quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k = ‖defectOrig‖ / ‖step‖ := hRatioEq
      _ ≤ ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := hTransportBound
      _ = 0 := by simp [hDefectWeightedZero]
      _ = ‖S‖ ^ (2 : ℕ) *
            (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) *
              Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step) := by
            simp [Gstar, S, step, weightedStep,
              Chapter05Theorem5420LocalContraction.dfpErrorAngle, hden, hWeightedNormZero]
  · have hAngleEq :
        Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step =
          ‖defectWeighted‖ /
            (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
              (A.B k - Gstar) * ‖weightedStep‖) := by
      have hAngleEqBase :
          Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step =
            ‖Matrix.toEuclideanLin
                ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
                weightedStep‖ /
              (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) * ‖weightedStep‖) := by
        -- Off the guarded branch, `dfpErrorAngle` is the weighted normalized defect ratio.
        simpa [Gstar, S, step, weightedStep] using
          (Chapter05Theorem5420LocalContraction.dfpErrorAngle_eq_weightedRatio_of_den_ne_local
            Gstar
            (A.B k)
            step
            hden)
      have hDefectExplicit :
          defectWeighted =
            Matrix.toEuclideanLin
              ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
              weightedStep := by
        -- Rewrite the weighted defect to the explicit conjugated difference used by
        -- `dfpErrorAngle`.
        calc
          defectWeighted = Matrix.toEuclideanLin (Btilde - 1) weightedStep := by
            rfl
          _ = Matrix.toEuclideanLin (S⁻¹ * (A.B k - Gstar) * S⁻¹) weightedStep := by
                simp [Btilde, hConjGstar, sub_eq_add_neg, Matrix.mul_add, Matrix.add_mul,
                  Matrix.mul_assoc]
          _ =
              Matrix.toEuclideanLin
                ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
                weightedStep := by
                  simp [Gstar, S]
      calc
        Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step =
            ‖Matrix.toEuclideanLin
                ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
                weightedStep‖ /
              (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) * ‖weightedStep‖) :=
          hAngleEqBase
        _ = ‖defectWeighted‖ /
              (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) * ‖weightedStep‖) := by
              rw [hDefectExplicit]
    have hWeightedNormNe :
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) ≠
          0 := by
      intro hzero
      exact hden <| by simp [hzero]
    have hWeightedStepNormNe : ‖weightedStep‖ ≠ 0 := norm_ne_zero_iff.mpr hWeightedStepNe
    have hWeightedRatioRewrite :
        ‖defectWeighted‖ / ‖weightedStep‖ =
          Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
            Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step := by
      calc
        ‖defectWeighted‖ / ‖weightedStep‖
            =
          Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
            (‖defectWeighted‖ /
              (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) * ‖weightedStep‖)) := by
                field_simp [hWeightedNormNe, hWeightedStepNormNe, div_eq_mul_inv]
        _ =
          Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar (A.B k - Gstar) *
            Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step := by
              rw [hAngleEq]
    calc
      quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k = ‖defectOrig‖ / ‖step‖ := hRatioEq
      _ ≤ ‖S‖ ^ (2 : ℕ) * (‖defectWeighted‖ / ‖weightedStep‖) := hTransportBound
      _ = ‖S‖ ^ (2 : ℕ) *
            (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
                (A.B k - Gstar) *
              Chapter05Theorem5420LocalContraction.dfpErrorAngle Gstar (A.B k) step) := by
            rw [hWeightedRatioRewrite]

/-- Helper for Chapter05 Theorem 5.4.20: an additive control
`a (k + 1) ≤ a k + C * σ k` iterates to a tail bound by the corresponding partial sum of `σ`. -/
lemma tail_le_of_additiveControl
    {a σ : ℕ → ℝ} {C : ℝ}
    (hC_nonneg : 0 ≤ C)
    (hσ_nonneg : ∀ k : ℕ, 0 ≤ σ k)
    (hrec : ∀ k : ℕ, a (k + 1) ≤ a k + C * σ k) :
    ∀ n m : ℕ,
      a (n + m) ≤ a n + C * ∑ i ∈ Finset.range m, σ (n + i) := by
  intro n m
  induction m with
  | zero =>
      simp
  | succ m hm =>
      -- Peel off one step of the additive control and then reuse the induction hypothesis on the
      -- remaining tail.
      calc
        a (n + (m + 1)) = a ((n + m) + 1) := by rw [Nat.add_assoc]
        _ ≤ a (n + m) + C * σ (n + m) := hrec (n + m)
        _ ≤ (a n + C * ∑ i ∈ Finset.range m, σ (n + i)) + C * σ (n + m) := by
              gcongr
        _ = a n + C * ∑ i ∈ Finset.range (m + 1), σ (n + i) := by
              rw [Finset.sum_range_succ]
              ring

/-- Helper for Chapter05 Theorem 5.4.20: if a nonnegative scalar sequence has no subsequence
converging to `0`, then it is eventually bounded below by some positive constant. -/
lemma eventually_pos_of_not_hasSubsequenceTendstoTo_zero
    {a : ℕ → ℝ}
    (ha_nonneg : ∀ n : ℕ, 0 ≤ a n)
    (hno : ¬ HasSubsequenceTendstoTo a 0) :
    ∃ ω > 0, ∀ᶠ k in atTop, ω ≤ a k := by
  by_contra hcontra
  have hsmall :
      ∀ ε > 0, ∃ᶠ k in atTop, a k < ε := by
    intro ε hε
    have hnot_event :
        ¬ ∀ᶠ k in atTop, ε ≤ a k := by
      intro hEvent
      exact hcontra ⟨ε, hε, hEvent⟩
    simpa [Filter.Frequently, not_lt] using hnot_event
  have hsmall_inv :
      ∀ n : ℕ, ∃ᶠ k in atTop, a k < 1 / ((n : ℝ) + 1) := by
    intro n
    exact hsmall (1 / ((n : ℝ) + 1)) (by positivity)
  rcases extraction_forall_of_frequently hsmall_inv with ⟨φ, hφ, hφ_small⟩
  have hUpper :
      ∀ n : ℕ, a (φ n) ≤ 1 / ((n : ℝ) + 1) := by
    intro n
    exact le_of_lt (hφ_small n)
  have hSubseq :
      Tendsto (a ∘ φ) atTop (nhds 0) := by
    refine squeeze_zero' ?_ ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    · exact Eventually.of_forall fun n ↦ ha_nonneg (φ n)
    · exact Eventually.of_forall hUpper
  exact hno ⟨φ, hφ, hSubseq⟩

/-- Helper for Chapter05 Theorem 5.4.20: `Q`-superlinear convergence upgrades to the Chapter 3
little-`o` superlinear owner as soon as exact hits on the limit point stay fixed at the next
step. -/
theorem hasSuperlinearConvergenceTo_of_qSuperlinear_and_stepStable
    {x : ℕ → Point} {xStar : Point}
    (hQ : HasQSuperlinearConvergenceTo x xStar)
    (hStable : ∀ k : ℕ, x k = xStar → x (k + 1) = xStar) :
    HasSuperlinearConvergenceTo x xStar := by
  refine ⟨hQ.tendsto, ?_⟩
  refine Asymptotics.IsLittleO.of_bound ?_
  intro c hc
  have hRatio :
      ∀ᶠ k in atTop, qErrorRatio x xStar 1 k < c := by
    exact hQ.ratio_tendsto.eventually (Iio_mem_nhds hc)
  filter_upwards [hRatio] with k hk
  by_cases hxk : x k = xStar
  · -- Hitting the limit freezes the next step, so both numerator and denominator vanish.
    have hxnext : x (k + 1) = xStar := hStable k hxk
    have hzero : ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := by
      simp [hxk, hxnext]
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hzero
  · -- Otherwise the `Q`-ratio bound can be cleared through the positive denominator.
    have hnorm_pos : 0 < ‖x k - xStar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hxk)
    have hratio_le :
        ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ < c := by
      simpa [qErrorRatio_apply] using hk
    have hbound :
        ‖x (k + 1) - xStar‖ < c * ‖x k - xStar‖ := by
      exact (div_lt_iff₀ hnorm_pos).mp hratio_le
    have hbound_le :
        ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖ := le_of_lt hbound
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hbound_le
/-- Helper for Chapter05 Theorem 5.4.20: if a stopping-aware DFP iteration starts exactly at
`h.xStar`, then the stationary branch from Chapter05 Theorem 5.4.15 makes the whole iterate
sequence constant, hence superlinear in the canonical Chapter 3 sense. -/
theorem dfpIteration_hasSuperlinearConvergenceTo_of_x0_eq_xStar
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (hx0 : A.x0 = h.xStar) :
    HasSuperlinearConvergenceTo A h.xStar := by
  refine ⟨?_, ?_⟩
  · -- The stationary-data lemma identifies the whole iterate sequence with the constant limit.
    have hconst : A.x = fun _ ↦ h.xStar := by
      funext k
      exact (dfpIteration_stationaryData_of_x0_eq_xStar h A hx0 k).1
    change Tendsto A.x atTop (nhds h.xStar)
    rw [hconst]
    exact (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ h.xStar) atTop (nhds h.xStar))
  · -- The next-step error is identically `0`, so the superlinear little-`o` bound is trivial.
    refine Asymptotics.IsLittleO.of_bound ?_
    intro c hc
    refine Filter.Eventually.of_forall ?_
    intro k
    have hxk : A k = h.xStar :=
      (dfpIteration_stationaryData_of_x0_eq_xStar h A hx0 k).1
    have hxk1 : A (k + 1) = h.xStar :=
      (dfpIteration_stationaryData_of_x0_eq_xStar h A hx0 (k + 1)).1
    have hzero : ‖A (k + 1) - h.xStar‖ ≤ c * ‖A k - h.xStar‖ := by
      simp [hxk, hxk1]
    simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
      hzero

/-- Helper for Chapter05 Theorem 5.4.20: the superlinear rate depends only on the realized
iterate sequence, so same-start uniqueness for stopping-aware DFP iterations transports
`HasSuperlinearConvergenceTo` across any two iterations with the same initial data. -/
theorem dfpIteration_hasSuperlinearConvergenceTo_of_sameInitialData
    {D : Set Point} {f : Point → ℝ} {xStar : Point}
    {A1 A2 : DFPHessianIteration D f}
    (hA1 : HasSuperlinearConvergenceTo A1 xStar)
    (hx0 : A1.x0 = A2.x0)
    (hB0 : A1.B0 = A2.B0) :
    HasSuperlinearConvergenceTo A2 xStar := by
  have hEq : ∀ k : ℕ, A1 k = A2 k := fun k ↦
    (dfpIteration_eq_of_sameInitialData hx0 hB0 k).1
  refine ⟨?_, ?_⟩
  · -- Stagewise equality of the iterate sequences preserves the convergence limit.
    change Tendsto A2.x atTop (nhds xStar)
    have hSeqEq : A2.x = A1.x := by
      funext k
      rw [← hEq k]
    simpa [hSeqEq] using hA1.tendsto
  · -- The next/current error sequences are the same after rewriting by the stagewise equality.
    have hNextEq :
        (fun k ↦ ‖A2 (k + 1) - xStar‖) = fun k ↦ ‖A1 (k + 1) - xStar‖ := by
      funext k
      rw [← hEq (k + 1)]
    have hCurrEq :
        (fun k ↦ ‖A2 k - xStar‖) = fun k ↦ ‖A1 k - xStar‖ := by
      funext k
      rw [← hEq k]
    simpa [hNextEq, hCurrEq] using hA1.isLittleO

/-- Helper for Chapter05 Theorem 5.4.20: once a stopping-aware DFP iteration records a zero
gradient at stage `k`, the stationary branch forces every later iterate to stay at `A k`, every
later Hessian approximation to stay at `A.B k`, and every later recorded gradient to stay zero. -/
theorem dfpIteration_stationaryTail_of_zeroGradient
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianIteration D f)
    {k : ℕ}
    (hgk : A.g k = 0) :
    ∀ m : ℕ, A (k + m) = A k ∧ A.B (k + m) = A.B k ∧ A.g (k + m) = 0 := by
  intro m
  induction m with
  | zero =>
      -- The tail starts at stage `k`, where the zero-gradient hypothesis is already given.
      exact ⟨rfl, rfl, hgk⟩
  | succ m hm =>
      rcases hm with ⟨hxm, hBm, hgm⟩
      have hFrozen : A.x (k + m + 1) = A.x (k + m) ∧ A.B (k + m + 1) = A.B (k + m) :=
        A.stationaryContinuation (k + m) hgm
      have hGradCurr : HasGradientAt f 0 (A.x (k + m)) := by
        -- The current stage already records the zero gradient at the frozen iterate.
        simpa [hgm] using A.hasGradientAt (k + m)
      have hGradNext : HasGradientAt f (A.g (k + m + 1)) (A.x (k + m)) := by
        -- The next iterate is the same point, so gradient uniqueness forces the next gradient
        -- to stay zero as well.
        simpa [hFrozen.1] using A.hasGradientAt (k + m + 1)
      have hgmNext : A.g (k + m + 1) = 0 :=
        hGradNext.unique hGradCurr
      exact
        ⟨by simpa [Nat.add_assoc, hxm] using hFrozen.1,
          by simpa [Nat.add_assoc, hBm] using hFrozen.2,
          by simpa [Nat.add_assoc] using hgmNext⟩

/-- Helper for Chapter05 Theorem 5.4.20: if a stopping-aware DFP iteration ever hits `h.xStar`,
the stationary branch makes the tail identically equal to `h.xStar`, so the convergence rate is
superlinear in the Chapter 3 little-`o` sense. -/
theorem dfpIteration_hasSuperlinearConvergenceTo_of_hit_xStar
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (hlinear : LinearlyConvergesTo A h.xStar)
    (hHit : ∃ k0 : ℕ, A k0 = h.xStar) :
    HasSuperlinearConvergenceTo A h.xStar := by
  rcases hHit with ⟨k0, hk0⟩
  have hGradStar : HasGradientAt f 0 h.xStar := by
    -- The strong-local minimizer assumptions provide the canonical zero gradient at `h.xStar`.
    simpa [h.gradient_eq_zero] using
      (h.differentiableAt_xStar.hasGradientAt : HasGradientAt f (gradient f h.xStar) h.xStar)
  have hk0GradAt : HasGradientAt f (A.g k0) h.xStar := by
    -- At the hitting stage, the recorded gradient lives at `h.xStar`.
    simpa [hk0] using A.hasGradientAt k0
  have hk0Grad : A.g k0 = 0 :=
    hk0GradAt.unique hGradStar
  have hTail := dfpIteration_stationaryTail_of_zeroGradient A hk0Grad
  refine ⟨(linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1, ?_⟩
  refine Asymptotics.IsLittleO.of_bound ?_
  intro c hc
  refine Filter.eventually_atTop.2 ?_
  refine ⟨k0, ?_⟩
  intro k hk
  have hkEq : k0 + (k - k0) = k := Nat.add_sub_of_le hk
  have hk1Eq : k0 + (k + 1 - k0) = k + 1 := Nat.add_sub_of_le (Nat.le_trans hk (Nat.le_succ _))
  have hxk : A k = h.xStar := by
    -- Every stage on the tail coincides with the first hitting stage.
    calc
      A k = A (k0 + (k - k0)) := by rw [hkEq]
      _ = A k0 := (hTail (k - k0)).1
      _ = h.xStar := hk0
  have hxk1 : A (k + 1) = h.xStar := by
    -- The same stationary-tail argument applies one step later.
    calc
      A (k + 1) = A (k0 + (k + 1 - k0)) := by rw [hk1Eq]
      _ = A k0 := (hTail (k + 1 - k0)).1
      _ = h.xStar := hk0
  have hzero : ‖A (k + 1) - h.xStar‖ ≤ c * ‖A k - h.xStar‖ := by
    simp [hxk, hxk1]
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] using
    hzero

/-- Helper for Chapter05 Theorem 5.4.20: on the no-hit branch of a stopping-aware DFP
iteration, every recorded gradient is nonzero. Otherwise the stationary branch would freeze a
tail at some iterate, and the ambient convergence to `h.xStar` would force a forbidden hit. -/
theorem DFPHessianIteration.gradient_ne_zero_of_noHit
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    ∀ k : ℕ, A.g k ≠ 0 := by
  intro k hg
  have hTailConst : ∀ m : ℕ, A (k + m) = A k := fun m ↦
    (dfpIteration_stationaryTail_of_zeroGradient A hg m).1
  have hTailTendsto : Tendsto (fun m : ℕ ↦ A (k + m)) atTop (nhds h.xStar) := by
    -- Shift the convergent iteration to the tail starting at the zero-gradient stage.
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat k).2 h_tendsto
  have hConstTendsto : Tendsto (fun _ : ℕ ↦ A k) atTop (nhds h.xStar) := by
    -- The stationary-tail lemma turns that shifted tail into a constant sequence.
    exact Tendsto.congr' (Filter.Eventually.of_forall hTailConst) hTailTendsto
  have hxk : h.xStar = A k := tendsto_nhds_unique hConstTendsto tendsto_const_nhds
  exact hNoHit ⟨k, hxk.symm⟩

/-- Helper for Chapter05 Theorem 5.4.20: a no-hit stopping-aware DFP iteration is already a
genuine `DFPHessianRun`, because the active DFP step, curvature, and update formulas are
available at every stage. -/
def DFPHessianIteration.toRunOfNoHit
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (h_tendsto : Tendsto A atTop (nhds h.xStar))
    (hNoHit : ¬ ∃ k0 : ℕ, A k0 = h.xStar) :
    DFPHessianRun D f :=
  { B0 := A.B0
    x := A.x
    B := A.B
    g := A.g
    B_zero := A.B_zero
    iterates_mem := A.iterates_mem
    hasGradientAt := A.hasGradientAt
    matrices_posDef := A.matrices_posDef
    step_eq := fun k ↦ by
      -- The no-hit branch provides the nonzero-gradient hypothesis required by the active-step
      -- field of the stopping-aware owner.
      exact
        A.step_eq k <|
          A.gradient_ne_zero_of_noHit h h_tendsto hNoHit k
    secant_curvature_pos := fun k ↦ by
      -- The strict secant-curvature field is likewise available on every no-hit stage.
      exact
        A.secant_curvature_pos k <|
          A.gradient_ne_zero_of_noHit h h_tendsto hNoHit k
    dfp_update := fun k ↦ by
      -- The Hessian update is the active DFP update because the stationary branch never fires.
      exact
        A.dfp_update k <|
          A.gradient_ne_zero_of_noHit h h_tendsto hNoHit k }

/-- Helper for Chapter05 Theorem 5.4.20: after localizing a linearly convergent DFP run to a
small tail ball, the transported secant residual `‖ỹₖ - s̃ₖ‖` is eventually bounded by a fixed
multiple of `dfpSigma (A k) (A (k + 1)) h.xStar * ‖s̃ₖ‖`. -/
theorem DFPHessianRun.weightedSecantRelativeBound_eventually_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A h.xStar) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sigma : ℕ → ℝ := fun k ↦ dfpSigma (A k) (A (k + 1)) h.xStar
    let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    ∃ c > 0, ∀ᶠ k in atTop, ‖yTilde k - sTilde k‖ ≤ c * sigma k * ‖sTilde k‖ := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ dfpSigma (A k) (A (k + 1)) h.xStar
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
  let c : ℝ := c0 + 1
  have hc : 0 < c := by
    dsimp [c, c0]
    positivity
  rcases
      chooseOneThirdRadiusLocal h h_oneThird with
    ⟨ρ, hρ, hρ_le, hβ⟩
  have h_tendsto : Tendsto A atTop (nhds h.xStar) :=
    (linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1
  have h_tendsto_shift : Tendsto (fun k : ℕ ↦ A (k + 1)) atTop (nhds h.xStar) := by
    exact (Filter.tendsto_add_atTop_iff_nat 1).2 h_tendsto
  rcases (Metric.tendsto_atTop.mp h_tendsto) ρ hρ with ⟨N0, hN0⟩
  rcases (Metric.tendsto_atTop.mp h_tendsto_shift) ρ hρ with ⟨N1, hN1⟩
  refine ⟨c, hc, Filter.eventually_atTop.2 ?_⟩
  refine ⟨max N0 N1, ?_⟩
  intro k hk
  have hxk : A k ∈ Metric.ball h.xStar ρ := by
    simpa [Metric.mem_ball] using hN0 k (le_trans (le_max_left _ _) hk)
  have hxk1 : A.x (k + 1) ∈ Metric.ball h.xStar ρ := by
    simpa [Metric.mem_ball] using hN1 k (le_trans (le_max_right _ _) hk)
  rcases
      weightedSecantRelativeBoundOnBallLocal
        (h := h) (A := A) (k := k) hρ_le hβ hxk hxk1 with
    ⟨hRes, _hBeta⟩
  have hSigmaNonneg : 0 ≤ sigma k := by
    dsimp [sigma, dfpSigma]
    positivity
  have hc0_le_c : c0 ≤ c := by
    dsimp [c]
    linarith
  have hRes' : ‖yTilde k - sTilde k‖ ≤ c0 * sigma k * ‖sTilde k‖ := by
    simpa [Gstar, S, sigma, sTilde, yTilde, c0] using hRes
  have hScale : c0 * sigma k * ‖sTilde k‖ ≤ c * sigma k * ‖sTilde k‖ := by
    have hTermNonneg : 0 ≤ sigma k * ‖sTilde k‖ := by
      exact mul_nonneg hSigmaNonneg (norm_nonneg _)
    calc
      c0 * sigma k * ‖sTilde k‖ = c0 * (sigma k * ‖sTilde k‖) := by ring
      _ ≤ c * (sigma k * ‖sTilde k‖) := by
            exact mul_le_mul_of_nonneg_right hc0_le_c hTermNonneg
      _ = c * sigma k * ‖sTilde k‖ := by ring
  exact hRes'.trans hScale

/-- Helper for Chapter05 Theorem 5.4.20: the same localized weighted secant residual estimate
forces the weighted secant slope `dotProduct s̃ₖ ỹₖ / ‖s̃ₖ‖²` to stay above
`1 - c * dfpSigma (A k) (A (k + 1)) h.xStar` on the tail. -/
theorem DFPHessianRun.weightedSecantSlopeLowerBound_eventually_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A h.xStar) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sigma : ℕ → ℝ := fun k ↦ dfpSigma (A k) (A (k + 1)) h.xStar
    let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
    let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
    ∃ c > 0, ∀ᶠ k in atTop, 1 - c * sigma k ≤ dotProduct (sTilde k) (yTilde k) / ‖sTilde k‖ ^ (2 : ℕ) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  let sigma : ℕ → ℝ := fun k ↦ dfpSigma (A k) (A (k + 1)) h.xStar
  let sTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S (A (k + 1) - A k)
  let yTilde : ℕ → Point := fun k ↦ Matrix.toEuclideanLin S⁻¹ (A.g (k + 1) - A.g k)
  rcases
      DFPHessianRun.weightedSecantRelativeBound_eventually_local
        h
        h_oneThird
        A
        hlinear with
    ⟨c, hc, hTail⟩
  have hOneSymm : (1 : MatrixN).IsSymm := by
    simp
  have hOneDet : IsUnit ((1 : MatrixN).det) := by
    simpa
  refine ⟨c, hc, ?_⟩
  filter_upwards [hTail] with k hk
  have hsTildeNe : sTilde k ≠ 0 := by
    intro hsZero
    have hRecover :
        Matrix.toEuclideanLin S⁻¹ (sTilde k) = A.x (k + 1) - A.x k := by
      -- The fixed square-root transport recovers the original DFP step from `s̃ₖ`.
      simpa [Gstar, S, sTilde] using
        Chapter05Theorem5420LocalContraction.sqrtWeightedStep_recover_local
          (h := h) (A := A) (k := k)
    have hStepZero : A.x (k + 1) - A.x k = 0 := by
      simpa [hsZero] using hRecover.symm
    have hCurv : 0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) := by
      simpa using A.secant_curvature_pos k
    simpa [hStepZero] using hCurv
  have hsSqPos : 0 < ‖sTilde k‖ ^ (2 : ℕ) := by
    positivity
  have hBounds :=
    curvaturePairing_bounds_of_inverseSecantResidual_le
      (1 : MatrixN)
      hOneSymm
      hOneDet
      (c * sigma k)
      (sTilde k)
      (yTilde k)
      (by
        simpa [sigma, sTilde, yTilde, inv_one, sub_eq_add_neg, mul_assoc] using hk)
  -- Divide the lower curvature bound by `‖s̃ₖ‖²` to obtain the slope lower estimate.
  have hLower :
      (1 - c * sigma k) * ‖sTilde k‖ ^ (2 : ℕ) ≤ dotProduct (sTilde k) (yTilde k) := by
    simpa using hBounds.1
  exact (le_div_iff₀ hsSqPos).2 hLower

/-- Helper for Chapter05 Theorem 5.4.20: replacing the exact local coefficient
`βk = ‖S⁻¹‖² * h.γ * σk` by the fixed multiplier `c = ‖S⁻¹‖² * h.γ + 1` provides the positive
scalar package used in the tail argument. -/
private theorem betaBoundBySigmaMultiplier_local
    {D : Set Point}
    {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
    let c0 : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ
    let c : ℝ := c0 + 1
    let σk : ℝ := dfpSigma (A.x k) (A.x (k + 1)) h.xStar
    let βk : ℝ := c0 * σk
    βk ≤ c * σk ∧ 0 < c ∧ 0 < (5 / 2 : ℝ) * c := by
  have hc0_nonneg : 0 ≤ ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ := by
    exact mul_nonneg (by positivity) h.gamma_nonneg
  have hσ_nonneg : 0 ≤ dfpSigma (A.x k) (A.x (k + 1)) h.xStar := by
    dsimp [dfpSigma]
    positivity
  have hc_pos : 0 < ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  have hc0_le_c :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤
        ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ + 1 := by
    linarith
  refine ⟨?_, hc_pos, ?_⟩
  · -- The enlarged multiplier `c = c0 + 1` dominates the exact local coefficient `c0`.
    exact mul_le_mul_of_nonneg_right hc0_le_c hσ_nonneg
  · -- Positivity of `c` immediately gives the positivity of the scaled tail constant.
    have hfiveHalves : 0 < (5 / 2 : ℝ) := by norm_num
    exact mul_pos hfiveHalves hc_pos

theorem DFPHessianRun.weightedDefectRatio_tendstoZero_of_linear_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A h.xStar)
    {ρ deltaTube : ℝ}
    (hρ_le : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hStages :
      ∀ k : ℕ, A k ∈ Metric.ball h.xStar ρ ∧ A (k + 1) ∈ Metric.ball h.xStar ρ)
    (hTube :
      ∀ k : ℕ,
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (A.B k - dfpReferenceHessian h) ≤
          deltaTube) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    Tendsto
      (fun k ↦
        ‖Matrix.toEuclideanLin ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin S (A (k + 1) - A k))‖ /
          ‖Matrix.toEuclideanLin S (A (k + 1) - A k)‖)
      atTop
      (nhds 0) := by
  -- Route correction: the weighted-ratio limit now closes directly in this file against the
  -- witness-local contraction surface, so the theorem no longer quantifies over arbitrary tails.
  simpa using
    Chapter05Theorem5420LocalContraction.weightedDefectRatio_tendstoZero_of_linear_support
      (h := h)
      (A := A)
      hlinear
      hρ_le
      hβ
      hdeltaTube
      hStages
      hTube

/-- Helper for Chapter05 Theorem 5.4.20: after converting a no-hit stopping-aware iteration to a
genuine DFP run, the witness-supplied ball and weighted-tube data reduce the remaining DFP work
to the source telescoping estimate on the weighted Hessian error. -/
theorem DFPHessianRun.hessianSecantErrorRatio_tendsto_zero_of_linear
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A h.xStar)
    {ρ deltaTube : ℝ}
    (hρ_le : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hStages :
      ∀ k : ℕ, A k ∈ Metric.ball h.xStar ρ ∧ A (k + 1) ∈ Metric.ball h.xStar ρ)
    (hTube :
      ∀ k : ℕ,
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (A.B k - dfpReferenceHessian h) ≤
          deltaTube) :
    Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.B A) atTop (nhds 0) := by
  let Gstar : MatrixN := dfpReferenceHessian h
  let S : MatrixN := CFC.sqrt Gstar
  let weightedRatio : ℕ → ℝ :=
    fun k ↦
      ‖Matrix.toEuclideanLin ((((CFC.sqrt Gstar)⁻¹) * (A.B k - Gstar) * ((CFC.sqrt Gstar)⁻¹) : MatrixN))
          (Matrix.toEuclideanLin S (A (k + 1) - A k))‖ /
        ‖Matrix.toEuclideanLin S (A (k + 1) - A k)‖
  have hWeightedZero : Tendsto weightedRatio atTop (nhds 0) := by
    -- Route correction: the remaining DFP-specific surface is the witness-local weighted defect
    -- ratio, not a generic linear-support wrapper.
    simpa [Gstar, S, weightedRatio] using
      DFPHessianRun.weightedDefectRatio_tendstoZero_of_linear_local
        h
        A
        hlinear
        hρ_le
        hβ
        hdeltaTube
        hStages
        hTube
  have hNonneg :
      ∀ᶠ k in atTop, 0 ≤ quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k := by
    exact Eventually.of_forall fun k ↦ by
      rw [quasiNewtonHessianSecantErrorRatio_apply]
      exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hUpper :
      ∀ᶠ k in atTop,
        quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k ≤
          ‖S‖ ^ (2 : ℕ) * weightedRatio k := by
    refine Eventually.of_forall ?_
    intro k
    calc
      quasiNewtonHessianSecantErrorRatio f h.xStar A.B A k
          ≤
        ‖S‖ ^ (2 : ℕ) *
          (Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm Gstar
              (A.B k - Gstar) *
            Chapter05Theorem5420LocalContraction.dfpErrorAngle
              Gstar (A.B k) (A (k + 1) - A k)) := by
              simpa [Gstar, S] using
                DFPHessianRun.hessianSecantErrorRatio_le_sqrtWeightSq_mul_errorNorm_mul_angle
                  h A k
      _ = ‖S‖ ^ (2 : ℕ) * weightedRatio k := by
            rw [Chapter05Theorem5420LocalContraction.weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
              Gstar (A.B k) (A (k + 1) - A k)]
  have hMajor :
      Tendsto (fun k ↦ ‖S‖ ^ (2 : ℕ) * weightedRatio k) atTop (nhds 0) := by
    simpa using hWeightedZero.const_mul (‖S‖ ^ (2 : ℕ))
  -- Squeeze the secant ratio by the transported weighted defect ratio and the fixed square-root
  -- constant.
  exact squeeze_zero' hNonneg hUpper hMajor

/-- Helper for Chapter05 Theorem 5.4.20: once the no-hit run inherits the witness-local ball and
weighted-tube data, the secant-ratio criterion upgrades it from linear to superlinear
convergence. -/
theorem DFPHessianRun.hasSuperlinearConvergenceTo_of_linear
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (hlinear : LinearlyConvergesTo A h.xStar)
    {ρ deltaTube : ℝ}
    (hρ_le : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hStages :
      ∀ k : ℕ, A k ∈ Metric.ball h.xStar ρ ∧ A (k + 1) ∈ Metric.ball h.xStar ρ)
    (hTube :
      ∀ k : ℕ,
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (A.B k - dfpReferenceHessian h) ≤
          deltaTube) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have h_tendsto : Tendsto A atTop (nhds h.xStar) :=
    (linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1
  have hSecant :
      Tendsto (quasiNewtonHessianSecantErrorRatio f h.xStar A.B A) atTop (nhds 0) :=
    DFPHessianRun.hessianSecantErrorRatio_tendsto_zero_of_linear
      h
      A
      hlinear
      hρ_le
      hβ
      hdeltaTube
      hStages
      hTube
  have hQ : HasQSuperlinearConvergenceTo A h.xStar := by
    have hStep :
        ∀ k : ℕ, A (k + 1) = A k - Matrix.toEuclideanLin ((A.B k)⁻¹) (gradient f (A k)) := by
      intro k
      have hGradk : gradient f (A k) = A.g k := by
        simpa using (A.hasGradientAt k).gradient
      rw [hGradk]
      simpa using A.step_eq k
    -- The Chapter 5 secant-ratio criterion upgrades the run to `Q`-superlinear convergence once
    -- the Hessian secant-error ratio is known to vanish.
    exact
      (quasiNewton_superlinear_iff_hessianSecantErrorRatio_tendsto_zero
        f h A.B A A.matrices_posDef hStep h_tendsto).2 hSecant
  have hStable : ∀ k : ℕ, A k = h.xStar → A (k + 1) = h.xStar := by
    intro k hk
    have hGradStar : HasGradientAt f 0 h.xStar := by
      -- The standing strong-local minimizer assumptions force the gradient at `x*` to vanish.
      simpa [h.gradient_eq_zero] using
        (h.differentiableAt_xStar.hasGradientAt : HasGradientAt f (gradient f h.xStar) h.xStar)
    have hGradk : HasGradientAt f (A.g k) h.xStar := by
      -- Rewriting the iterate value puts the stored gradient at the minimizer.
      simpa [hk] using A.hasGradientAt k
    have hgk : A.g k = 0 := hGradk.unique hGradStar
    -- Once the gradient vanishes at stage `k`, the DFP step formula fixes the next iterate.
    calc
      A (k + 1) = A k - Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) := by
        simpa using A.step_eq k
      _ = h.xStar - Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) := by rw [hk]
      _ = h.xStar := by simp [hgk]
  -- Upgrade `Q`-superlinear convergence to the Chapter 3 little-`o` owner using step stability.
  exact hasSuperlinearConvergenceTo_of_qSuperlinear_and_stepStable hQ hStable


/-- Helper for Chapter05 Theorem 5.4.20: once a stopping-aware DFP iteration carries the
witness-supplied ball and weighted-tube data, the remaining DFP-specific work is exactly the
transport of that witness package through the no-hit conversion. -/
theorem DFPHessianIteration.hasSuperlinearConvergenceTo_of_linear
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (hlinear : LinearlyConvergesTo A h.xStar)
    {ρ deltaTube : ℝ}
    (hρ_le : ρ ≤ h.ε)
    (hβ :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hdeltaTube : deltaTube ≤ (1 / 16 : ℝ))
    (hStages :
      ∀ k : ℕ, A k ∈ Metric.ball h.xStar ρ ∧ A (k + 1) ∈ Metric.ball h.xStar ρ)
    (hTube :
      ∀ k : ℕ,
        Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (A.B k - dfpReferenceHessian h) ≤
          deltaTube) :
    HasSuperlinearConvergenceTo A h.xStar := by
  have h_tendsto : Tendsto A atTop (nhds h.xStar) :=
    (linearlyConvergesTo_tendsto_and_summableErrorNorm hlinear).1
  by_cases hHit : ∃ k0 : ℕ, A k0 = h.xStar
  · -- Once the stopping-aware iteration hits `h.xStar`, the stationary branch forces the rest of
    -- the sequence to stay there, so the superlinear little-`o` bound is immediate.
    exact dfpIteration_hasSuperlinearConvergenceTo_of_hit_xStar h A hlinear hHit
  · -- On the moving branch, convert the stopping-aware owner to a genuine DFP run and isolate
    -- the witness-local weighted contraction on the induced no-hit run.
    let R : DFPHessianRun D f := A.toRunOfNoHit h h_tendsto hHit
    have hlinearR : LinearlyConvergesTo R h.xStar := by
      -- The no-hit bridge preserves the realized iterate sequence exactly.
      simpa [R, DFPHessianIteration.toRunOfNoHit] using hlinear
    have hStagesR :
        ∀ k : ℕ, R k ∈ Metric.ball h.xStar ρ ∧ R (k + 1) ∈ Metric.ball h.xStar ρ := by
      intro k
      simpa [R, DFPHessianIteration.toRunOfNoHit] using hStages k
    have hTubeR :
        ∀ k : ℕ,
          Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
              (dfpReferenceHessian h)
              (R.B k - dfpReferenceHessian h) ≤
            deltaTube := by
      intro k
      simpa [R, DFPHessianIteration.toRunOfNoHit] using hTube k
    have hsuperR : HasSuperlinearConvergenceTo R h.xStar :=
      DFPHessianRun.hasSuperlinearConvergenceTo_of_linear
        h
        R
        hlinearR
        hρ_le
        hβ
        hdeltaTube
        hStagesR
        hTubeR
    have hsuperIter :
        HasSuperlinearConvergenceTo (DFPHessianRun.toDFPHessianIteration R) h.xStar := by
      -- The run and its induced stopping-aware owner have the same iterate sequence.
      simpa [R, DFPHessianIteration.toRunOfNoHit, DFPHessianRun.toDFPHessianIteration] using
        hsuperR
    -- Same-start uniqueness transports the superlinear rate back from the no-hit run owner to
    -- the original stopping-aware iteration.
    exact
      dfpIteration_hasSuperlinearConvergenceTo_of_sameInitialData
        hsuperIter
        (by
          simp [R, DFPHessianIteration.toRunOfNoHit, DFPHessianRun.toDFPHessianIteration,
            DFPHessianRun.x0, A.x_zero])
        (by
          simp [R, DFPHessianIteration.toRunOfNoHit, DFPHessianRun.toDFPHessianIteration])

/-- Helper for Chapter05 Theorem 5.4.20: once the small-start linear owner is known and one
same-start stopping-aware DFP iteration is proved superlinear, same-start uniqueness upgrades
the whole package to `DFPSmallStartSuperlinearConvergence`. -/
theorem dfpSmallStartSuperlinearConvergence_of_smallStart_and_exists_superlinearIteration
    {D : Set Point} {f : Point → ℝ} {xStar x0 : Point} {B0 : MatrixN}
    (hsmall : DFPSmallStartConvergence D f xStar x0 B0)
    (hexists :
      ∃ A : DFPHessianIteration D f,
        A.x0 = x0 ∧ A.B0 = B0 ∧ HasSuperlinearConvergenceTo A xStar) :
    DFPSmallStartSuperlinearConvergence D f xStar x0 B0 := by
  rcases hexists with ⟨A, hx0, hB0, hsuper⟩
  refine
    { exists_run := hsmall.exists_run
      linear := hsmall.linear
      superlinear := ?_ }
  intro A' hx0' hB0'
  -- Same-start uniqueness reduces every superlinear obligation to the chosen witness iteration.
  exact
    dfpIteration_hasSuperlinearConvergenceTo_of_sameInitialData
      hsuper
      (hx0.trans hx0'.symm)
      (hB0.trans hB0'.symm)

/-- Helper for Chapter05 Theorem 5.4.20: on the moving branch `x₀ ≠ x*`, the remaining proof
obligation is to build one linearly convergent stopping-aware DFP witness from the generic
Theorem 5.4.9 Jacobian small-start package. -/
theorem exists_nonstationaryLinearlyConvergentDfpIteration_of_small_initial_errors_local
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ A : DFPHessianIteration D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A h.xStar := by
  -- Route correction: the theorem body is now reduced to the exact source wrapper around one
  -- theorem-local Jacobian small-start witness and the already ported Jacobian-to-DFP transport.
  rcases
      dfpStoppingSmallStartJacobianWitness
        D
        f
        h
        h_oneThird with
    ⟨ε, hε, δ, hδ, hsmall⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0neq hx0 hB0 hB0_pos
  rcases hsmall x0 B0 hx0neq hx0 hB0 hB0_pos with
    ⟨ρ, hρ, hρle, δDom, hδDom, AJ, hcurvBall, hlinear⟩
  let AJD := jacobianIteration_ofBallSubsetDomain h AJ
  have hCurv :
      ∀ k : ℕ, gradient f (AJD.x k) ≠ 0 →
        0 < dotProduct
          (AJD.x (k + 1) - AJD.x k)
          (gradient f (AJD.x (k + 1)) - gradient f (AJD.x k)) := by
    -- The promoted iteration keeps the same point/Jacobian data, so the Lyapunov-domain
    -- curvature argument applies unchanged after transporting the ambient domain.
    exact jacobianStoppingCurvature_onLyapunovDom h AJD hcurvBall
  have hB0op : (operatorToMatrix (matrixToOperator B0)).PosDef := by
    -- The Jacobian-side seed is exactly the transported matrix seed.
    simpa using hB0_pos
  rcases
      jacobianStoppingToDfpIteration
        (h := h)
        (AJ := AJD)
        hB0op
        hCurv
        (by simpa using hlinear) with
    ⟨A, hxA, hBA, hAlinear⟩
  refine ⟨A, hxA, ?_, hAlinear⟩
  -- Transporting the Jacobian seed back to matrices recovers the prescribed initial Hessian.
  simpa using hBA

/-- Helper for Chapter05 Theorem 5.4.20: sufficiently small initial DFP errors already produce
the linear small-start owner from Chapter05 Theorem 5.4.15 once the nonstationary witness is
available locally. -/
theorem dfpMethod_linearlyConvergesTo_of_small_initial_errors_local
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      DFPSmallStartConvergence D f h.xStar x0 B0 := by
  rcases
      exists_nonstationaryLinearlyConvergentDfpIteration_of_small_initial_errors_local
        D f h h_oneThird with
    ⟨ε, hε, δ, hδ, hMoving⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0 hB0_pos
  by_cases hx0xStar : x0 = h.xStar
  · -- The exact stationary seed is already covered by the constant stopping-aware iteration.
    simpa [hx0xStar] using dfpSmallStartConvergence_of_x0_eq_xStar h B0 hB0_pos
  · -- The moving branch now reduces to one convergent witness plus same-start uniqueness.
    exact
      dfpSmallStartConvergence_of_exists_linearlyConvergentIteration <|
        hMoving x0 B0 hx0xStar hx0 hB0 hB0_pos

/-- Theorem 5 4 20 (sun_yuan_otm_ch05_theorem_5_4_20_0268, Chapter05 Theorem 5.4.20): under the
assumptions of
Chapter05 Theorem 5.4.15, there exist `ε > 0` and `δ > 0` such that every Hessian-side DFP run
generated by `(5.4.79)`-`(5.4.80)` from initial data `x0`, `B0` satisfying
`‖x0 - h.xStar‖ < ε`,
`dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ`, and positive-definite
seed matrix `B0` converges to `h.xStar` superlinearly. The small-start DFP data are recorded by
the Chapter 5 owner `DFPSmallStartConvergence`, and this theorem packages the superlinear
refinement into the reusable owner `DFPSmallStartSuperlinearConvergence`, whose rate conclusion
is expressed by the canonical Chapter 3 owner `HasSuperlinearConvergenceTo`. -/
theorem dfpMethod_tendsto_and_superlinear_of_small_initial_errors
    (D : Set (EuclideanSpace ℝ (Fin n))) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0,
      ∀ x0 : EuclideanSpace ℝ (Fin n), ∀ B0 : Matrix (Fin n) (Fin n) ℝ,
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      DFPSmallStartSuperlinearConvergence D f h.xStar x0 B0 := by
  rcases dfpMethod_linearlyConvergesTo_of_small_initial_errors_local D f h h_oneThird with
    ⟨εLinear, hεLinear, δLinear, hδLinear, hsmall⟩
  rcases
      Chapter05Theorem5420SmallStartWitness.existsLinearlyConvergentDfpIterationWithWeightedTube_local
        D
        f
        h
        h_oneThird with
    ⟨εWitness, hεWitness, δWitness, hδWitness, hwitness⟩
  let ε : ℝ := min εLinear εWitness
  let δ : ℝ := min δLinear δWitness
  have hε : 0 < ε := by
    exact lt_min hεLinear hεWitness
  have hδ : 0 < δ := by
    exact lt_min hδLinear hδWitness
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0 hB0_pos
  have hx0Linear : ‖x0 - h.xStar‖ < εLinear := by
    exact lt_of_lt_of_le hx0 (min_le_left _ _)
  have hB0Linear : dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δLinear := by
    exact lt_of_lt_of_le hB0 (min_le_left _ _)
  have hx0Witness : ‖x0 - h.xStar‖ < εWitness := by
    exact lt_of_lt_of_le hx0 (min_le_right _ _)
  have hB0Witness :
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δWitness := by
    exact lt_of_lt_of_le hB0 (min_le_right _ _)
  have hsmallLinear : DFPSmallStartConvergence D f h.xStar x0 B0 :=
    hsmall x0 B0 hx0Linear hB0Linear hB0_pos
  by_cases hx0xStar : x0 = h.xStar
  · -- The exact stationary seed is already superlinear because every same-start run is frozen.
    refine
      { exists_run := hsmallLinear.exists_run
        linear := hsmallLinear.linear
        superlinear := ?_ }
    intro A hxA hBA
    exact
      dfpIteration_hasSuperlinearConvergenceTo_of_x0_eq_xStar h A (hxA.trans hx0xStar)
  · -- Route correction: the remaining moving branch is now isolated to one missing witness
    -- upgrade from the imported weighted-tube witness, after which the same-start helper above
    -- closes the universal field immediately.
    rcases hwitness x0 B0 hx0xStar hx0Witness hB0Witness hB0_pos with
      ⟨A, hxA, hBA, hlinearA, ρ, hρ, hρle, hβ, deltaTube, hdeltaTubePos, hdeltaTubeLe,
        hStages, hTube⟩
    -- The moving branch now depends only on the witness-level superlinear upgrade that preserves
    -- the stagewise ball and weighted-tube data.
    have hsuperA : HasSuperlinearConvergenceTo A h.xStar :=
      let hTubeLocal :
          ∀ k : ℕ,
            Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm
                (dfpReferenceHessian h)
                (A.B k - dfpReferenceHessian h) ≤
              deltaTube := by
        intro k
        simpa [Chapter05Theorem5420LocalContraction.dfpSqrtWeightedMatrixNorm,
          Chapter05Theorem5420LocalContraction.dfpFrobeniusNorm,
          _root_.dfpSqrtWeightedMatrixNorm] using hTube k
      DFPHessianIteration.hasSuperlinearConvergenceTo_of_linear
        h
        A
        hlinearA
        hρle
        hβ
        hdeltaTubeLe
        hStages
        hTubeLocal
    -- Once one witness is superlinear, same-start uniqueness upgrades the whole small-start
    -- package to the reusable owner.
    exact
      dfpSmallStartSuperlinearConvergence_of_smallStart_and_exists_superlinearIteration
        hsmallLinear
        ⟨A, hxA, hBA, hsuperA⟩

end Chapter05Theorem5420
