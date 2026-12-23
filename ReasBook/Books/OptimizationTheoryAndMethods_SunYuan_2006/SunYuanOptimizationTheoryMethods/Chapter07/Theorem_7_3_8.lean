/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Order.Filter.Extr
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_1
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_4_6
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_2_6
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter07.Notation_7_1_extra_2
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_8.Sequence

noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

section Chapter07Theorem738

variable {m n : ℕ}

-- Domain sampling for this file:
-- * primary domain: finite-dimensional nonlinear least-squares Levenberg-Marquardt local rate;
-- * sampled owner declarations:
--   `IsLevenbergMarquardtArmijoSequence`,
--   `levenbergMarquardtLocalRateRatio`,
--   `leastSquaresCorrectionMatrix`,
--   `nonlinearLeastSquaresObjective`;
-- * source/core/bridge triage:
--   - reusable theorem-specific run data and the local-rate owner now live in the item-owned
--     foundation module `Theorem_7_3_8.Sequence`, where the run owner is a thin identity-scaling
--     specialization of the canonical Chapter 7 scaled Armijo owner;
--   - this target stays source-facing and keeps only the three labeled theorem statements;
-- * primitive data imported here: the Armijo run owner and the local spectral rate ratio;
-- * derived API kept in this file: the eventual full-step, local-rate, and strict-local-minimum
--   conclusions of Theorem 7.3.8.

section

variable {r : Point n → Residual m} {x : ℕ → Point n} {μ α : ℕ → ℝ} {mIndex : ℕ → ℕ}
variable {xStar : Point n}

/-- Helper for Chapter07 Theorem 7.3.8: stationarity of the nonlinear least-squares objective
forces the canonical Chapter 7 least-squares gradient owner to vanish at `xStar`. -/
private theorem leastSquaresGradient_eq_zero_of_stationary
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar) :
    leastSquaresGradient r xStar = 0 := by
  have hResidualDiff : DifferentiableAt ℝ r xStar := by
    exact
      (show ContDiffAt ℝ 1 r xStar from hResidualC2.of_le (by norm_num)).differentiableAt
        (by norm_num)
  -- Rewrite the stationary gradient through the source-facing least-squares owner.
  rw [← leastSquaresObjective_gradient_eq (r := r) (x := xStar) hResidualDiff]
  exact hStationary.gradient_eq_zero

/-- Helper for Chapter07 Theorem 7.3.8: local `C²` regularity of the residual map gives the same
pointwise `C²` regularity for the nonlinear least-squares objective. -/
private theorem nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
    (hResidualC2 : ContDiffAt ℝ 2 r xStar) :
    ContDiffAt ℝ 2 (nonlinearLeastSquaresObjective r) xStar := by
  -- Rewrite `f(x) = (1 / 2) * ‖r x‖²` once and transport the local `C²` regularity through that
  -- stable source expression.
  exact
    ((contDiffAt_const.mul (hResidualC2.norm_sq (𝕜 := ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ nonlinearLeastSquaresObjective_eq_half_norm_sq r y)

/-- Helper for Chapter07 Theorem 7.3.8: the Chapter 7 Hessian matrix owner at a `C²` point is the
matrix representation of the canonical Hessian operator of the nonlinear least-squares objective.
-/
private theorem leastSquaresHessianMatrix_toLinearMap_eq_hessianAt
    (hResidualC2 : ContDiffAt ℝ 2 r xStar) :
    Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) =
      (hessianAt (nonlinearLeastSquaresObjective r) xStar).toLinearMap := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  have hHessianEq :
      hessianMatrixAt f xStar = leastSquaresHessianMatrix r xStar := by
    simpa [f] using leastSquaresObjective_hessianMatrix_eq (r := r) (x := xStar) hResidualC2
  -- Compare both owners through the Euclidean matrix/continuous-linear-map equivalence once.
  calc
    Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar)
        = ((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
            (leastSquaresHessianMatrix r xStar) : Point n →ₗ[ℝ] Point n) := by
              symm
              exact Matrix.coe_toEuclideanCLM_eq_toEuclideanLin
                (leastSquaresHessianMatrix r xStar)
    _ = (hessianAt f xStar).toLinearMap := by
          rw [← hHessianEq]
          exact
            congrArg ContinuousLinearMap.toLinearMap (toEuclideanCLM_hessianMatrixAt f xStar)

/-- Helper for Chapter07 Theorem 7.3.8: the fixed-Hessian linearization of the least-squares
gradient at `xStar` is little-`o` of the iterate error. -/
private lemma leastSquaresGradientResidual_linearization_isLittleO_iterateError
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    (fun k : ℕ ↦
      leastSquaresGradient r (x k) +
        Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k)) =o[atTop]
      fun k ↦ x k - xStar := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  have hObjectiveC2 :
      ContDiffAt ℝ 2 f xStar :=
    nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
      (r := r) (xStar := xStar) hResidualC2
  have hResidualC1 : ContDiffAt ℝ 1 r xStar := by
    exact hResidualC2.of_le (by norm_num)
  have hResidualDiff : DifferentiableAt ℝ r xStar := by
    exact hResidualC1.differentiableAt (by norm_num)
  have hGradientDiffAt : DifferentiableAt ℝ (gradient f) xStar := by
    have hFDerivContDiffAt :
        ContDiffAt ℝ 1 (fderiv ℝ f) xStar :=
      hObjectiveC2.fderiv_right_succ
    have hGradientContDiffAt :
        ContDiffAt ℝ 1 (((InnerProductSpace.toDual ℝ (Point n)).symm) ∘ (fderiv ℝ f)) xStar := by
      -- A `C²` scalar objective has a `C¹` gradient once the derivative is moved through Riesz.
      exact
        (LinearIsometryEquiv.contDiff ((InnerProductSpace.toDual ℝ (Point n)).symm)).contDiffAt.comp
          xStar hFDerivContDiffAt
    change DifferentiableAt ℝ (((InnerProductSpace.toDual ℝ (Point n)).symm) ∘ (fderiv ℝ f)) xStar
    exact hGradientContDiffAt.differentiableAt (by norm_num)
  have hGradientDeriv :
      HasFDerivAt (gradient f) (hessianAt f xStar) xStar := by
    -- The Fréchet derivative of the gradient is exactly the Hessian owner at `xStar`.
    simpa [f, hessianAt] using hGradientDiffAt.hasFDerivAt
  have hGradientZero :
      gradient f xStar = 0 := by
    -- Stationarity kills the constant term in the first-order gradient remainder.
    rw [leastSquaresObjective_gradient_eq (r := r) (x := xStar) hResidualDiff]
    exact leastSquaresGradient_eq_zero_of_stationary
      (r := r) (xStar := xStar) hResidualC2 hStationary
  have hRemainderNhds :
      (fun y : Point n ↦
        gradient f y - gradient f xStar - hessianAt f xStar (y - xStar)) =o[nhds xStar]
        fun y : Point n ↦ y - xStar := by
    -- Use the Fréchet derivative remainder once at `xStar`.
    simpa [f, hessianAt] using hGradientDeriv.isLittleO
  have hRemainderAtTop :
      (fun k : ℕ ↦
        gradient f (x k) - gradient f xStar - hessianAt f xStar (x k - xStar)) =o[atTop]
        fun k ↦ x k - xStar := by
    -- Reindex the local remainder along the convergent iterate tail.
    refine (hRemainderNhds.comp_tendsto hTendsto).congr' ?_ ?_
    · exact Filter.Eventually.of_forall fun k ↦ rfl
    · exact Filter.Eventually.of_forall fun k ↦ rfl
  have hResidualC2Eventually :
      ∀ᶠ k : ℕ in atTop, ContDiffAt ℝ 2 r (x k) := by
    exact hTendsto.eventually (hResidualC2.eventually (by simp))
  have hRewrite :
      ∀ᶠ k : ℕ in atTop,
        gradient f (x k) - gradient f xStar - hessianAt f xStar (x k - xStar) =
          leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k) := by
    filter_upwards [hResidualC2Eventually] with k hkC2
    have hkC1 : ContDiffAt ℝ 1 r (x k) := by
      exact hkC2.of_le (by norm_num)
    have hResidualDiffAtK : DifferentiableAt ℝ r (x k) := by
      exact hkC1.differentiableAt (by norm_num)
    have hGradientEq :
        gradient f (x k) = leastSquaresGradient r (x k) := by
      simpa [f] using leastSquaresObjective_gradient_eq (r := r) (x := x k) hResidualDiffAtK
    have hHessianEq :
        hessianAt f xStar (x k - xStar) =
          Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (x k - xStar) := by
      simpa using
        congrArg (fun L : Point n →ₗ[ℝ] Point n ↦ L (x k - xStar))
          (leastSquaresHessianMatrix_toLinearMap_eq_hessianAt
            (r := r) (xStar := xStar) hResidualC2).symm
    have hReverseError :
        Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k) =
          -Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (x k - xStar) := by
      -- Flip the source error vector once through linearity of the Hessian action.
      rw [show xStar - x k = -(x k - xStar) by simp, map_neg]
    calc
      gradient f (x k) - gradient f xStar - hessianAt f xStar (x k - xStar)
          = leastSquaresGradient r (x k) -
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (x k - xStar) := by
                simp [hGradientEq, hGradientZero, hHessianEq]
      _ = leastSquaresGradient r (x k) +
            (-Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (x k - xStar)) := by
              simp [sub_eq_add_neg]
      _ = leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k) := by
              rw [hReverseError]
  exact hRemainderAtTop.congr' hRewrite (Filter.Eventually.of_forall fun k ↦ rfl)

/-- Helper for Chapter07 Theorem 7.3.8: the variation of the Hessian action along the iterate
tail is itself little-`o` of the iterate error. -/
private lemma leastSquaresHessianActionDefect_isLittleO_iterateError
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    (fun k : ℕ ↦
      Matrix.toEuclideanLin
        (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
        (xStar - x k)) =o[atTop]
      fun k ↦ x k - xStar := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  have hObjectiveC2 :
      ContDiffAt ℝ 2 f xStar :=
    nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
      (r := r) (xStar := xStar) hResidualC2
  have hHessianSeq :
      Tendsto (fun k : ℕ ↦ hessianAt f (x k)) atTop (nhds (hessianAt f xStar)) := by
    -- Continuity of the Hessian field at `xStar` transports directly along the iterate sequence.
    exact (continuousAt_hessianAt_of_contDiffAt (f := f) (x := xStar) hObjectiveC2).tendsto.comp
      hTendsto
  have hActionDiffTendsto :
      Tendsto (fun k : ℕ ↦ hessianAt f (x k) - hessianAt f xStar) atTop (nhds 0) := by
    simpa using
      hHessianSeq.sub
        (tendsto_const_nhds :
          Tendsto (fun _ : ℕ ↦ hessianAt f xStar) atTop (nhds (hessianAt f xStar)))
  have hResidualC2Eventually :
      ∀ᶠ k : ℕ in atTop, ContDiffAt ℝ 2 r (x k) := by
    exact hTendsto.eventually (hResidualC2.eventually (by simp))
  rw [Asymptotics.isLittleO_iff]
  intro c hc
  have hSmall :
      ∀ᶠ k : ℕ in atTop, ‖hessianAt f (x k) - hessianAt f xStar‖ ≤ c := by
    have hLt :
        ∀ᶠ k : ℕ in atTop, ‖hessianAt f (x k) - hessianAt f xStar‖ < c := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hActionDiffTendsto.eventually (Metric.ball_mem_nhds 0 hc)
    filter_upwards [hLt] with k hk
    exact le_of_lt hk
  filter_upwards [hSmall, hResidualC2Eventually] with k hkSmall hkC2
  have hToLinK :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) =
        (hessianAt f (x k)).toLinearMap :=
    leastSquaresHessianMatrix_toLinearMap_eq_hessianAt
      (r := r) (xStar := x k) hkC2
  have hToLinStar :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) =
        (hessianAt f xStar).toLinearMap :=
    leastSquaresHessianMatrix_toLinearMap_eq_hessianAt
      (r := r) (xStar := xStar) hResidualC2
  have hRewrite :
      Matrix.toEuclideanLin
          (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
          (xStar - x k) =
        (hessianAt f (x k) - hessianAt f xStar) (xStar - x k) := by
    -- Rewrite the matrix-action defect through the canonical Hessian operators once.
    calc
      Matrix.toEuclideanLin
          (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
          (xStar - x k)
          = Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k) -
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k) := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      _ = (hessianAt f (x k)).toLinearMap (xStar - x k) -
            (hessianAt f xStar).toLinearMap (xStar - x k) := by
              rw [hToLinK, hToLinStar]
      _ = (hessianAt f (x k) - hessianAt f xStar) (xStar - x k) := by
            rfl
  calc
    ‖Matrix.toEuclideanLin
        (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
        (xStar - x k)‖
        = ‖(hessianAt f (x k) - hessianAt f xStar) (xStar - x k)‖ := by
            rw [hRewrite]
    _ ≤ ‖hessianAt f (x k) - hessianAt f xStar‖ * ‖xStar - x k‖ := by
          exact (hessianAt f (x k) - hessianAt f xStar).le_opNorm (xStar - x k)
    _ ≤ c * ‖xStar - x k‖ := by
          gcongr
    _ = c * ‖x k - xStar‖ := by
          rw [show ‖xStar - x k‖ = ‖x k - xStar‖ by simp [norm_sub_rev]]

/-- Helper for Chapter07 Theorem 7.3.8: the full source gradient remainder
`g(x_k) + G(x_k)(xStar - x_k)` is little-`o` of the iterate error. -/
private lemma leastSquaresGradientRemainder_isLittleO_iterateError
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    (fun k : ℕ ↦
      leastSquaresGradient r (x k) +
        Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)) =o[atTop]
      fun k ↦ x k - xStar := by
  have hFixed :
      (fun k : ℕ ↦
        leastSquaresGradient r (x k) +
          Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k)) =o[atTop]
        fun k ↦ x k - xStar :=
    leastSquaresGradientResidual_linearization_isLittleO_iterateError
      (r := r) (x := x) (xStar := xStar) hResidualC2 hStationary hTendsto
  have hDefect :
      (fun k : ℕ ↦
        Matrix.toEuclideanLin
          (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
          (xStar - x k)) =o[atTop]
        fun k ↦ x k - xStar :=
    leastSquaresHessianActionDefect_isLittleO_iterateError
      (r := r) (x := x) (xStar := xStar) hResidualC2 hTendsto
  have hRewrite :
      (fun k : ℕ ↦
        leastSquaresGradient r (x k) +
          Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)) =
        (fun k : ℕ ↦
          (leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) (xStar - x k)) +
            Matrix.toEuclideanLin
              (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar)
              (xStar - x k)) := by
    funext k
    -- Expand `G(x_k) = G(xStar) + (G(x_k) - G(xStar))` at the single action point `xStar - x_k`.
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg,
      add_assoc, add_left_comm, add_comm]
  -- Route correction: the stalled source remainder is now split into the fixed-Hessian
  -- first-order Taylor defect plus the vanishing Hessian-action perturbation.
  rw [hRewrite]
  exact hFixed.add hDefect

/-- Helper for Chapter07 Theorem 7.3.8: the norm ratio of the source gradient remainder tends to
`0`, matching the textbook `ε_k ‖x_k - xStar‖` formulation. -/
private lemma leastSquaresGradientRemainder_ratio_tendsto_zero
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦
        ‖leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ /
          ‖x k - xStar‖)
      atTop
      (nhds 0) := by
  have hLittle :
      (fun k : ℕ ↦
        leastSquaresGradient r (x k) +
          Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)) =o[atTop]
        fun k ↦ x k - xStar :=
    leastSquaresGradientRemainder_isLittleO_iterateError
      (r := r) (x := x) (xStar := xStar) hResidualC2 hStationary hTendsto
  have hZeroCompat :
      ∀ᶠ k : ℕ in atTop,
        x k - xStar = 0 →
          leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k) = 0 := by
    filter_upwards with k hk
    have hxk : x k = xStar := sub_eq_zero.mp hk
    have hGradientZero :
        leastSquaresGradient r xStar = 0 :=
      leastSquaresGradient_eq_zero_of_stationary
        (r := r) (xStar := xStar) hResidualC2 hStationary
    rw [hxk]
    simp [hGradientZero]
  have hNormZeroCompat :
      ∀ᶠ k : ℕ in atTop,
        ‖x k - xStar‖ = 0 →
          ‖leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ = 0 := by
    filter_upwards [hZeroCompat] with k hk hkNorm
    rw [norm_eq_zero] at hkNorm ⊢
    exact hk hkNorm
  exact (Asymptotics.isLittleO_iff_tendsto' hNormZeroCompat).mp (hLittle.norm_left.norm_right)

/-- Helper for Chapter07 Theorem 7.3.8: the identity-scaled Levenberg-Marquardt direction is the
negative inverse regularized normal matrix applied to the canonical least-squares gradient. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : Point n) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) =
      Matrix.toEuclideanLin (A * B) v := by
  -- Move once to coordinates, where this is ordinary `mulVec` associativity.
  apply WithLp.ofLp_injective
  simp [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]

/-- Helper for Chapter07 Theorem 7.3.8: the identity-scaled Levenberg-Marquardt direction is the
negative inverse regularized normal matrix applied to the canonical least-squares gradient. -/
private theorem levenbergMarquardtDirection_eq_neg_inv_apply_gradient
    (r : Point n → Residual m) (μ : ℝ) (x : Point n) :
    levenbergMarquardtDirection r μ x =
      -Matrix.toEuclideanLin
        ((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹)
        (leastSquaresGradient r x) := by
  -- Normalize the step once through the inverse regularized normal matrix.
  rw [levenbergMarquardtDirection_eq, scaledLevenbergMarquardtDirection_eq,
    gaussNewtonNormalMatrix_eq]
  congr 1
  rw [← toEuclideanLin_mul_apply]
  simp [leastSquaresGradient, scaledLevenbergMarquardtRegularizedNormalMatrix]

/-- Helper for Chapter07 Theorem 7.3.8: convergence of the iterates to `xStar` makes the stored
Jacobian matrices converge to the Jacobian at `xStar`. -/
private theorem residualJacobianMatrix_tendsto_atLimit
    (hResidualC1 : ContDiffAt ℝ 1 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦ residualJacobianMatrix r (x k))
      atTop
      (nhds (residualJacobianMatrix r xStar)) := by
  have hFDeriv :
      Tendsto (fun k : ℕ ↦ fderiv ℝ r (x k)) atTop (nhds (fderiv ℝ r xStar)) := by
    exact (hResidualC1.continuousAt_fderiv (by norm_num)).tendsto.comp hTendsto
  change Tendsto
      (fun k : ℕ ↦
        fun row : Fin m ↦ fun col : Fin n ↦ residualJacobianMatrix r (x k) row col)
      atTop
      (nhds
        (fun row : Fin m ↦ fun col : Fin n ↦ residualJacobianMatrix r xStar row col))
  rw [tendsto_pi_nhds]
  intro row
  rw [tendsto_pi_nhds]
  intro col
  have hApply :
      Tendsto
        (fun k : ℕ ↦ (fderiv ℝ r (x k)) (EuclideanSpace.basisFun (Fin n) ℝ col))
        atTop
        (nhds ((fderiv ℝ r xStar) (EuclideanSpace.basisFun (Fin n) ℝ col))) := by
    -- Evaluate the derivative on a basis vector before reading the corresponding coordinate.
    exact
      (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
        (hFDeriv.prodMk_nhds tendsto_const_nhds)
  have hCoord :
      Tendsto
        (fun k : ℕ ↦ ((fderiv ℝ r (x k)) (EuclideanSpace.basisFun (Fin n) ℝ col)) row)
        atTop
        (nhds (((fderiv ℝ r xStar) (EuclideanSpace.basisFun (Fin n) ℝ col)) row)) := by
    -- Move once to the residual coordinate used in the Jacobian matrix owner.
    exact (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) row).continuousAt.tendsto.comp hApply
  simpa [residualJacobianMatrix, LinearMap.toMatrix_apply] using hCoord

/-- Helper for Chapter07 Theorem 7.3.8: the Gauss-Newton normal matrices converge to the limit
normal matrix at `xStar` along the convergent iterate sequence. -/
private theorem gaussNewtonNormalMatrix_tendsto_atLimit
    (hResidualC1 : ContDiffAt ℝ 1 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k))
      atTop
      (nhds (gaussNewtonNormalMatrix r xStar)) := by
  have hJacobian :
      Tendsto
        (fun k : ℕ ↦ residualJacobianMatrix r (x k))
        atTop
        (nhds (residualJacobianMatrix r xStar)) :=
    residualJacobianMatrix_tendsto_atLimit (r := r) (x := x) (xStar := xStar)
      hResidualC1 hTendsto
  have hJacobianTranspose :
      Tendsto
        (fun k : ℕ ↦ (residualJacobianMatrix r (x k))ᵀ)
        atTop
        (nhds ((residualJacobianMatrix r xStar)ᵀ)) := by
    -- Transpose is continuous on the finite-dimensional matrix space.
    exact (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hJacobian
  have hMul :
      Tendsto
        (fun k : ℕ ↦
          (residualJacobianMatrix r (x k))ᵀ * residualJacobianMatrix r (x k))
        atTop
        (nhds ((residualJacobianMatrix r xStar)ᵀ * residualJacobianMatrix r xStar)) := by
    -- Rewrite the Gauss-Newton normal matrix once as `J(x)ᵀ * J(x)`.
    exact
      (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.tendsto.comp
        (hJacobianTranspose.prodMk_nhds hJacobian)
  simpa [gaussNewtonNormalMatrix_eq] using hMul

/-- Helper for Chapter07 Theorem 7.3.8: the canonical least-squares gradient converges to its
limit value at `xStar` along the convergent iterate sequence. -/
private theorem leastSquaresGradient_tendsto_atLimit
    (hResidualC1 : ContDiffAt ℝ 1 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦ leastSquaresGradient r (x k))
      atTop
      (nhds (leastSquaresGradient r xStar)) := by
  have hResidual :
      Tendsto (fun k : ℕ ↦ r (x k)) atTop (nhds (r xStar)) :=
    hResidualC1.continuousAt.tendsto.comp hTendsto
  have hResidualCoord :
      Tendsto (fun k : ℕ ↦ (r (x k)).ofLp) atTop (nhds (r xStar).ofLp) := by
    exact ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin m ↦ ℝ)).tendsto _).comp hResidual
  have hJacobian :
      Tendsto
        (fun k : ℕ ↦ residualJacobianMatrix r (x k))
        atTop
        (nhds (residualJacobianMatrix r xStar)) :=
    residualJacobianMatrix_tendsto_atLimit
      (r := r) (x := x) (xStar := xStar) hResidualC1 hTendsto
  have hJacobianTranspose :
      Tendsto
        (fun k : ℕ ↦ (residualJacobianMatrix r (x k))ᵀ)
        atTop
        (nhds ((residualJacobianMatrix r xStar)ᵀ)) := by
    -- Transpose is continuous on the finite-dimensional matrix space.
    exact (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hJacobian
  have hCoord :
      Tendsto
        (fun k : ℕ ↦
          ((residualJacobianMatrix r (x k))ᵀ).mulVec ((r (x k)).ofLp))
        atTop
        (nhds (((residualJacobianMatrix r xStar)ᵀ).mulVec ((r xStar).ofLp))) := by
    -- Compare the varying Jacobian transpose and residual vector directly in coordinates.
    exact (Continuous.matrix_mulVec continuous_fst continuous_snd).continuousAt.tendsto.comp
      (hJacobianTranspose.prodMk_nhds hResidualCoord)
  have hApply :
      Tendsto
        (fun k : ℕ ↦
          Matrix.toEuclideanLin ((residualJacobianMatrix r (x k))ᵀ) (r (x k)))
        atTop
        (nhds (Matrix.toEuclideanLin ((residualJacobianMatrix r xStar)ᵀ) (r xStar))) := by
    -- Return from raw coordinate vectors to the Euclidean-space owner of `J(x)ᵀ r(x)`.
    exact ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hCoord
  simpa [leastSquaresGradient, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hApply

/-- Helper for Chapter07 Theorem 7.3.8: the least-squares Hessian matrices converge to the
limit Hessian matrix at `xStar` along the convergent iterate sequence. -/
private theorem leastSquaresHessianMatrix_tendsto_atLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦ leastSquaresHessianMatrix r (x k))
      atTop
      (nhds (leastSquaresHessianMatrix r xStar)) := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  let Φ : Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n := Matrix.toEuclideanCLM
  have hObjectiveC2 :
      ContDiffAt ℝ 2 f xStar :=
    nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
      (r := r) (xStar := xStar) hResidualC2
  have hHessian :
      Tendsto (fun k : ℕ ↦ hessianAt f (x k)) atTop (nhds (hessianAt f xStar)) := by
    -- Continuity of the Hessian field at `xStar` transports directly along the iterate tail.
    exact (continuousAt_hessianAt_of_contDiffAt (f := f) (x := xStar) hObjectiveC2).tendsto.comp
      hTendsto
  have hResidualC2Eventually :
      ∀ᶠ k : ℕ in atTop, ContDiffAt ℝ 2 r (x k) := by
    exact hTendsto.eventually (hResidualC2.eventually (by simp))
  have hRewrite :
      ∀ᶠ k : ℕ in atTop,
        (Φ (leastSquaresHessianMatrix r (x k)) : Point n →L[ℝ] Point n) = hessianAt f (x k) := by
    filter_upwards [hResidualC2Eventually] with k hkC2
    have hMatrixEq :
        hessianMatrixAt f (x k) = leastSquaresHessianMatrix r (x k) := by
      simpa [f] using leastSquaresObjective_hessianMatrix_eq (r := r) (x := x k) hkC2
    -- Route correction: transport the whole Hessian matrix through `Matrix.toEuclideanCLM`
    -- instead of re-entering the fragile basis-coordinate spelling.
    calc
      (Φ (leastSquaresHessianMatrix r (x k)) : Point n →L[ℝ] Point n)
          = Φ (hessianMatrixAt f (x k)) := by rw [← hMatrixEq]
      _ = hessianAt f (x k) := by
            simp [Φ]
  have hLimitEq :
      (Φ (leastSquaresHessianMatrix r xStar) : Point n →L[ℝ] Point n) = hessianAt f xStar := by
    have hMatrixEq :
        hessianMatrixAt f xStar = leastSquaresHessianMatrix r xStar := by
      simpa [f] using leastSquaresObjective_hessianMatrix_eq (r := r) (x := xStar) hResidualC2
    -- The same whole-object bridge identifies the limit Hessian matrix with `hessianAt f xStar`.
    calc
      (Φ (leastSquaresHessianMatrix r xStar) : Point n →L[ℝ] Point n)
          = Φ (hessianMatrixAt f xStar) := by rw [← hMatrixEq]
      _ = hessianAt f xStar := by
            simp [Φ]
  have hCLM :
      Tendsto
        (fun k : ℕ ↦ (Φ (leastSquaresHessianMatrix r (x k)) : Point n →L[ℝ] Point n))
        atTop
        (nhds (Φ (leastSquaresHessianMatrix r xStar) : Point n →L[ℝ] Point n)) := by
    -- First prove convergence in the stable continuous-linear-map normal form.
    have hHessianAtLimit :
        Tendsto
          (fun k : ℕ ↦ hessianAt f (x k))
          atTop
          (nhds (Φ (leastSquaresHessianMatrix r xStar) : Point n →L[ℝ] Point n)) := by
      simpa [hLimitEq] using hHessian
    have hRewriteEq :
        (fun k : ℕ ↦ hessianAt f (x k)) =ᶠ[atTop]
          fun k : ℕ ↦ (Φ (leastSquaresHessianMatrix r (x k)) : Point n →L[ℝ] Point n) := by
      filter_upwards [hRewrite] with k hk
      exact hk.symm
    exact hHessianAtLimit.congr' hRewriteEq
  rw [tendsto_iff_norm_sub_tendsto_zero]
  rw [tendsto_iff_norm_sub_tendsto_zero] at hCLM
  -- Return from the CLM world to matrices using the isometric `ℓ₂`-operator norm owner.
  refine Tendsto.congr' ?_ hCLM
  filter_upwards with k
  simpa [Φ, map_sub] using
    (Matrix.l2_opNorm_toEuclideanCLM
      (leastSquaresHessianMatrix r (x k) - leastSquaresHessianMatrix r xStar))

/-- Helper for Chapter07 Theorem 7.3.8: the correction matrices
`leastSquaresCorrectionMatrix r (x k)` converge to the limit correction matrix at `xStar`. -/
private theorem leastSquaresCorrectionMatrix_tendsto_atLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar)) :
    Tendsto
      (fun k : ℕ ↦ leastSquaresCorrectionMatrix r (x k))
      atTop
      (nhds (leastSquaresCorrectionMatrix r xStar)) := by
  have hResidualC1 : ContDiffAt ℝ 1 r xStar := by
    exact hResidualC2.of_le (by norm_num)
  have hHessian :
      Tendsto
        (fun k : ℕ ↦ leastSquaresHessianMatrix r (x k))
        atTop
        (nhds (leastSquaresHessianMatrix r xStar)) :=
    leastSquaresHessianMatrix_tendsto_atLimit
      (r := r) (x := x) (xStar := xStar) hResidualC2 hTendsto
  have hGauss :
      Tendsto
        (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k))
        atTop
        (nhds (gaussNewtonNormalMatrix r xStar)) :=
    gaussNewtonNormalMatrix_tendsto_atLimit
      (r := r) (x := x) (xStar := xStar) hResidualC1 hTendsto
  -- Rewrite `S(x) = G(x) - A(x)` once before taking the limit.
  have hRewrite :
      (fun k : ℕ ↦ leastSquaresCorrectionMatrix r (x k)) =
        (fun k : ℕ ↦
          leastSquaresHessianMatrix r (x k) - gaussNewtonNormalMatrix r (x k)) := by
    funext k
    ext row col
    simp [leastSquaresHessianMatrix, leastSquaresCorrectionMatrix, gaussNewtonNormalMatrix_eq]
  rw [hRewrite]
  simpa [leastSquaresHessianMatrix, leastSquaresCorrectionMatrix, gaussNewtonNormalMatrix_eq] using
    hHessian.sub hGauss

/-- Helper for Chapter07 Theorem 7.3.8: the identity-regularized normal matrices converge to the
Gauss-Newton normal matrix at `xStar` because the damping parameters tend to `0`. -/
private theorem regularizedNormalMatrix_tendsto_atLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))
      atTop
      (nhds (gaussNewtonNormalMatrix r xStar)) := by
  have hResidualC1 : ContDiffAt ℝ 1 r xStar := by
    exact hResidualC2.of_le (by norm_num)
  have hGram :
      Tendsto
        (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k))
        atTop
        (nhds (gaussNewtonNormalMatrix r xStar)) :=
    gaussNewtonNormalMatrix_tendsto_atLimit (r := r) (x := x) (xStar := xStar)
      hResidualC1 hTendsto
  have hDamping :
      Tendsto
        (fun k : ℕ ↦ μ k • (1 : MatrixN n))
        atTop
        (nhds ((0 : ℝ) • (1 : MatrixN n))) := by
    -- The identity-matrix damping term depends continuously on the scalar parameter.
    have hSmul :
        Continuous fun t : ℝ ↦ t • (1 : MatrixN n) :=
      continuous_id.smul continuous_const
    exact hSmul.continuousAt.tendsto.comp hMuTendsto
  simpa using hGram.add hDamping

/-- Helper for Chapter07 Theorem 7.3.8: a positive smallest public eigenvalue of
`J(xStar)ᵀ J(xStar)` yields positive definiteness of the Gauss-Newton normal matrix at `xStar`. -/
private theorem gaussNewtonNormalMatrix_posDef_of_smallestEigenvalue_pos
    (hn : 0 < n)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) :
    (gaussNewtonNormalMatrix r xStar).PosDef := by
  let hA : (gaussNewtonNormalMatrix r xStar).IsHermitian :=
    isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)
  rw [hA.posDef_iff_eigenvalues_pos]
  intro i
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let j : Fin (Fintype.card (Fin n)) := e.symm i
  have hEigenvalue :
      hA.eigenvalues i = hA.eigenvalues₀ j := by
    -- Unfold the public eigenvalue owner once so the lower endpoint comparison stays on
    -- `eigenvalues₀`.
    simp [Matrix.IsHermitian.eigenvalues, e, j]
  have hj_last :
      j ≤ (⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ :
        Fin (Fintype.card (Fin n))) := by
    rw [Fin.le_iff_val_le_val]
    exact Nat.le_pred_of_lt (by simpa using j.isLt)
  have hLower :
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ ≤
        hA.eigenvalues i := by
    rw [hEigenvalue]
    exact hA.eigenvalues₀_antitone hj_last
  exact lt_of_lt_of_le hGram_smallest_pos hLower

/-- Helper for Chapter07 Theorem 7.3.8: the Euclidean action of a matrix is bounded by the
matrix `ℓ₂` operator norm. -/
private lemma matrix_toEuclideanLin_le_norm_mul
    (A : MatrixN n) (u : Point n) :
    ‖Matrix.toEuclideanLin A u‖ ≤ ‖A‖ * ‖u‖ := by
  -- Route correction: normalize once through `Matrix.toEuclideanCLM` so downstream norm estimates
  -- stay in the same stable operator-norm spelling.
  calc
    ‖Matrix.toEuclideanLin A u‖
        = ‖((Matrix.toEuclideanCLM :
            Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) A) u‖ := by
              rfl
    _ ≤ ‖((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) A)‖ * ‖u‖ := by
          exact ContinuousLinearMap.le_opNorm _ _
    _ = ‖A‖ * ‖u‖ := by
          rw [Matrix.l2_opNorm_toEuclideanCLM]

/-- Helper for Chapter07 Theorem 7.3.8: inversion is continuous at the positive definite limit
Gauss-Newton normal matrix. -/
private theorem regularizedNormalInverse_tendsto_atLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ (gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
      atTop
      (nhds ((gaussNewtonNormalMatrix r xStar)⁻¹)) := by
  have hLimitPosDef :
      (gaussNewtonNormalMatrix r xStar).PosDef :=
    gaussNewtonNormalMatrix_posDef_of_smallestEigenvalue_pos
      (r := r) (xStar := xStar) hn hGram_smallest_pos
  have hLimit :
      Tendsto
        (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))
        atTop
        (nhds (gaussNewtonNormalMatrix r xStar)) :=
    regularizedNormalMatrix_tendsto_atLimit
      (r := r) (x := x) (μ := μ) (xStar := xStar) hResidualC2 hTendsto hMuTendsto
  have hdet_ne :
      (gaussNewtonNormalMatrix r xStar).det ≠ 0 := by
    exact ((Matrix.isUnit_iff_isUnit_det _).mp hLimitPosDef.isUnit).ne_zero
  have hInvCont :
      ContinuousAt (fun M : MatrixN n ↦ M⁻¹) (gaussNewtonNormalMatrix r xStar) := by
    -- Positive definiteness gives invertibility, so matrix inversion is continuous at the limit.
    refine continuousAt_matrix_inv _ ?_
    simpa [Ring.inverse] using (continuousAt_inv₀ (x := (gaussNewtonNormalMatrix r xStar).det)
      hdet_ne)
  exact hInvCont.tendsto.comp hLimit

/-- Helper for Chapter07 Theorem 7.3.8: the identity-scaled Levenberg-Marquardt directions tend
to zero because both the regularized inverse and the least-squares gradient converge to their
limit values at `xStar`, and the latter vanishes by stationarity. -/
private theorem levenbergMarquardtDirection_tendsto_zero_atLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ levenbergMarquardtDirection r (μ k) (x k))
      atTop
      (nhds 0) := by
  have hResidualC1 : ContDiffAt ℝ 1 r xStar := by
    exact hResidualC2.of_le (by norm_num)
  have hGradientZero :
      leastSquaresGradient r xStar = 0 :=
    leastSquaresGradient_eq_zero_of_stationary
      (r := r) (xStar := xStar) hResidualC2 hStationary
  have hGrad :
      Tendsto
        (fun k : ℕ ↦ leastSquaresGradient r (x k))
        atTop
        (nhds (leastSquaresGradient r xStar)) :=
    leastSquaresGradient_tendsto_atLimit
      (r := r) (x := x) (xStar := xStar) hResidualC1 hTendsto
  have hInv :
      Tendsto
        (fun k : ℕ ↦ (gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
        atTop
        (nhds ((gaussNewtonNormalMatrix r xStar)⁻¹)) :=
    regularizedNormalInverse_tendsto_atLimit
      (r := r) (x := x) (μ := μ) (xStar := xStar) hResidualC2 hTendsto hn
      hGram_smallest_pos hMuTendsto
  have hGradCoord :
      Tendsto
        (fun k : ℕ ↦ (leastSquaresGradient r (x k)).ofLp)
        atTop
        (nhds (leastSquaresGradient r xStar).ofLp) := by
    -- Pass the Euclidean gradient limit through the coordinate chart once.
    change Tendsto
      (WithLp.ofLp ∘ fun k : ℕ ↦ leastSquaresGradient r (x k))
      atTop
      (nhds (leastSquaresGradient r xStar).ofLp)
    exact ((PiLp.continuous_ofLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hGrad
  have hCoord :
      Tendsto
        (fun k : ℕ ↦
          -((gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹).mulVec
            ((leastSquaresGradient r (x k)).ofLp))
        atTop
        (nhds
          (-((gaussNewtonNormalMatrix r xStar)⁻¹).mulVec
            (leastSquaresGradient r xStar).ofLp)) := by
    -- Compare the varying inverse matrices and gradient vectors at the raw coordinate level.
    exact
      ((Continuous.matrix_mulVec continuous_fst continuous_snd).neg.continuousAt.tendsto).comp
        (hInv.prodMk_nhds hGradCoord)
  have hExplicit :
      Tendsto
        (fun k : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
            (leastSquaresGradient r (x k)))
        atTop
        (nhds
          (-Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r xStar)⁻¹)
            (leastSquaresGradient r xStar))) := by
    -- Transfer the coordinatewise convergence back to the Euclidean-space notation.
    have hToLp :
        Tendsto
          (fun k : ℕ ↦
            WithLp.toLp 2
              (-((gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹).mulVec
                ((leastSquaresGradient r (x k)).ofLp)))
          atTop
          (nhds
            (WithLp.toLp 2
              (-((gaussNewtonNormalMatrix r xStar)⁻¹).mulVec
                (leastSquaresGradient r xStar).ofLp))) :=
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hCoord
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hToLp
  have hEq :
      (fun k : ℕ ↦ levenbergMarquardtDirection r (μ k) (x k)) =ᶠ[atTop]
        (fun k : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
            (leastSquaresGradient r (x k))) :=
    Filter.Eventually.of_forall fun k : ℕ ↦
      levenbergMarquardtDirection_eq_neg_inv_apply_gradient
        (r := r) (μ := μ k) (x := x k)
  -- Route correction: the step-smallness bridge is now a pure continuity argument at the
  -- stationary limit point, not another manual normal-equation expansion.
  simpa [hGradientZero] using Tendsto.congr' hEq.symm hExplicit

/-- Helper for Chapter07 Theorem 7.3.8: the full-step trial points `x_k + s_k` converge to the
same limit `xStar` once the iterates converge and the Levenberg-Marquardt directions vanish. -/
private theorem levenbergMarquardtTrialPoint_tendsto_atLimit
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hDirectionZero :
      Tendsto
        (fun k : ℕ ↦ levenbergMarquardtDirection r (μ k) (x k))
        atTop
        (nhds 0)) :
    Tendsto
      (fun k : ℕ ↦ x k + levenbergMarquardtDirection r (μ k) (x k))
      atTop
      (nhds xStar) := by
  -- Add the vanishing trial direction to the convergent iterate tail once.
  simpa using hTendsto.add hDirectionZero

/-- Helper for Chapter07 Theorem 7.3.8: once both trial endpoints are in a small ball around
`xStar`, the whole segment joining `x_k` to `x_k + s_k` stays in that ball. -/
private theorem eventually_levenbergMarquardtTrialSegment_subset_ball
    {ε : ℝ}
    (hε : 0 < ε)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hDirectionZero :
      Tendsto
        (fun k : ℕ ↦ levenbergMarquardtDirection r (μ k) (x k))
        atTop
        (nhds 0)) :
    ∀ᶠ k : ℕ in atTop,
      segment ℝ (x k) (x k + levenbergMarquardtDirection r (μ k) (x k)) ⊆ Metric.ball xStar ε := by
  have hTrialTendsto :
      Tendsto
        (fun k : ℕ ↦ x k + levenbergMarquardtDirection r (μ k) (x k))
        atTop
        (nhds xStar) :=
    levenbergMarquardtTrialPoint_tendsto_atLimit
      (r := r) (x := x) (μ := μ) (xStar := xStar) hTendsto hDirectionZero
  have hIterateBall : ∀ᶠ k : ℕ in atTop, x k ∈ Metric.ball xStar ε := by
    exact hTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  have hTrialBall :
      ∀ᶠ k : ℕ in atTop, x k + levenbergMarquardtDirection r (μ k) (x k) ∈ Metric.ball xStar ε := by
    exact hTrialTendsto.eventually (Metric.ball_mem_nhds xStar hε)
  filter_upwards [hIterateBall, hTrialBall] with k hkIterate hkTrial
  -- Convexity of the open ball keeps the entire trial segment in the same neighborhood.
  exact (convex_ball xStar ε).segment_subset hkIterate hkTrial

/-- Helper for Chapter07 Theorem 7.3.8: once exponent `0` satisfies the Armijo test, least
acceptance forces the stored step length to be the full step `1`. -/
private theorem step_eq_one_of_armijoAcceptsExponentZero
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (k : ℕ)
    (hAccepts :
      armijoAcceptsAtExponent
        (nonlinearLeastSquaresObjective r)
        (x k)
        (levenbergMarquardtDirection r (μ k) (x k))
        (leastSquaresGradient r (x k))
        run.β run.σ 1 0) :
    α k = 1 := by
  have hIndexLe : mIndex k ≤ 0 := (run.armijoIndex k).le_of_accepts hAccepts
  have hIndexZero : mIndex k = 0 := Nat.eq_zero_of_le_zero hIndexLe
  -- Rewrite the stored step length after collapsing the accepted exponent to `0`.
  rw [run.step_length k, hIndexZero]
  simp

/-- Helper for Chapter07 Theorem 7.3.8: once the Armijo step is eventually full, the iterate
error rewrites into the source bracket `-(A_k + μ_k I)⁻¹ (S_k e_k - μ_k e_k + r_k)` with
`e_k = x k - xStar` and `r_k = g_k + G_k (xStar - x k)`. -/
private theorem levenbergMarquardtFullStepError_eq_inverseResidual
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (k : ℕ)
    (hFullStep : α k = 1) :
    x (k + 1) - xStar =
      -Matrix.toEuclideanLin
        ((gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
        (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) (x k - xStar) -
          μ k • (x k - xStar) +
          (leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k))) := by
  let Areg : MatrixN n := gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n)
  let e : Point n := x k - xStar
  have hAregPosDef : Areg.PosDef := by
    simpa [Areg, scaledLevenbergMarquardtRegularizedNormalMatrix, gaussNewtonNormalMatrix_eq] using
      run.normalMatrix_posDef k
  have hUpdate :
      x (k + 1) = x k + levenbergMarquardtDirection r (μ k) (x k) := by
    -- Collapse the accepted Armijo step to the full step before rewriting the update.
    simpa [hFullStep, levenbergMarquardtDirection_eq,
      scaledLevenbergMarquardtDirection_eq] using run.update_eq k
  have hInv_apply :
      Matrix.toEuclideanLin (Areg⁻¹) (Matrix.toEuclideanLin Areg e) = e := by
    letI := hAregPosDef.isUnit.invertible
    -- The inverse regularized normal matrix cancels the forward action once.
    simpa [Areg] using
      (toEuclideanLin_mul_apply (A := Areg⁻¹) (B := Areg) (v := e)).trans (by simp [Areg])
  have hAregApply :
      Matrix.toEuclideanLin Areg e =
        Matrix.toEuclideanLin (gaussNewtonNormalMatrix r (x k)) e + μ k • e := by
    -- Expand the regularized normal matrix action into its Gauss-Newton and damping parts.
    apply WithLp.ofLp_injective
    simp [Areg, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      gaussNewtonNormalMatrix_eq]
  have hHessianApply :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) e =
        Matrix.toEuclideanLin (gaussNewtonNormalMatrix r (x k)) e +
          Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e := by
    -- Expand `G_k = A_k + S_k` at the error vector `e_k` exactly once.
    apply WithLp.ofLp_injective
    simp [leastSquaresHessianMatrix, e, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      gaussNewtonNormalMatrix_eq]
  have hReverseError :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k) =
        -Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) e := by
    -- Flip the source error vector `xStar - x k` into `-e_k` through linearity.
    rw [show xStar - x k = -e by simp [e], map_neg]
  have hBracket :
      leastSquaresGradient r (x k) - Matrix.toEuclideanLin Areg e =
        Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
          μ k • e +
          (leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)) := by
    -- Route correction: freeze the full-step error in the textbook `S_k e_k - μ_k e_k + r_k`
    -- bracket, so the later norm proof only estimates these three source terms.
    calc
      leastSquaresGradient r (x k) - Matrix.toEuclideanLin Areg e
          = leastSquaresGradient r (x k) -
              (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r (x k)) e + μ k • e) := by
                rw [hAregApply]
      _ = leastSquaresGradient r (x k) -
            Matrix.toEuclideanLin (gaussNewtonNormalMatrix r (x k)) e - μ k • e := by
              simp [sub_eq_add_neg, add_left_comm, add_comm]
      _ = Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e +
            (leastSquaresGradient r (x k) -
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) e) := by
                rw [hHessianApply]
                simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
      _ = Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e +
            (leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)) := by
                rw [hReverseError]
                simp [sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
  calc
    x (k + 1) - xStar = e + levenbergMarquardtDirection r (μ k) (x k) := by
      rw [hUpdate]
      simp [e, sub_eq_add_neg, add_assoc, add_left_comm, add_comm]
    _ = e -
          Matrix.toEuclideanLin (Areg⁻¹) (leastSquaresGradient r (x k)) := by
            rw [levenbergMarquardtDirection_eq_neg_inv_apply_gradient]
            simp [Areg, sub_eq_add_neg]
    _ = Matrix.toEuclideanLin (Areg⁻¹) (Matrix.toEuclideanLin Areg e) -
          Matrix.toEuclideanLin (Areg⁻¹) (leastSquaresGradient r (x k)) := by
            rw [hInv_apply]
    _ = Matrix.toEuclideanLin (Areg⁻¹)
          (Matrix.toEuclideanLin Areg e - leastSquaresGradient r (x k)) := by
            simp [sub_eq_add_neg]
    _ = -Matrix.toEuclideanLin (Areg⁻¹)
          (leastSquaresGradient r (x k) - Matrix.toEuclideanLin Areg e) := by
            rw [show Matrix.toEuclideanLin Areg e - leastSquaresGradient r (x k) =
              -(leastSquaresGradient r (x k) - Matrix.toEuclideanLin Areg e) by
                simp [sub_eq_add_neg, add_comm], map_neg]
    _ = -Matrix.toEuclideanLin (Areg⁻¹)
          (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
            μ k • e +
            (leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k))) := by
            rw [hBracket]
    _ = -Matrix.toEuclideanLin (Areg⁻¹)
          (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) (x k - xStar) -
            μ k • (x k - xStar) +
            (leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k))) := by
            simp [e]

/-- Helper for Chapter07 Theorem 7.3.8: on a full step, the textbook error quotient is bounded by
the inverse regularized normal-matrix norm times the correction norm, the damping size, and the
normalized gradient remainder. -/
private lemma fullStepErrorRatio_le_inverseCorrectionMajorant
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (k : ℕ)
    (hFullStep : α k = 1) :
    ‖x (k + 1) - xStar‖ / ‖x k - xStar‖ ≤
      ‖(gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹‖ *
        (‖leastSquaresCorrectionMatrix r (x k)‖ + μ k +
          ‖leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ /
            ‖x k - xStar‖) := by
  let Areg : MatrixN n := gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n)
  let e : Point n := x k - xStar
  let remainder : Point n :=
    leastSquaresGradient r (x k) +
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)
  have hMuNonneg : 0 ≤ μ k := le_of_lt (run.mu_pos k)
  have hErrorEq :
      x (k + 1) - xStar =
        -Matrix.toEuclideanLin (Areg⁻¹)
          (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
            μ k • e + remainder) := by
    -- Rewrite the full-step update once into the exact source residual bracket.
    simpa [Areg, e, remainder] using
      levenbergMarquardtFullStepError_eq_inverseResidual
        (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) (xStar := xStar)
        run k hFullStep
  by_cases he : ‖e‖ = 0
  · have heVec : e = 0 := norm_eq_zero.mp he
    have hxk : x k = xStar := by
      simpa [e] using sub_eq_zero.mp heVec
    have hGradientZero :
        leastSquaresGradient r xStar = 0 :=
      leastSquaresGradient_eq_zero_of_stationary
        (r := r) (xStar := xStar) hResidualC2 hStationary
    have hNextZero : ‖x (k + 1) - xStar‖ = 0 := by
      -- If the iterate already equals `xStar`, the full-step residual bracket is identically `0`.
      rw [hErrorEq, norm_neg]
      simp [hxk, hGradientZero, e, remainder]
    have hRightNonneg :
        0 ≤
          ‖Areg⁻¹‖ *
            (‖leastSquaresCorrectionMatrix r (x k)‖ + μ k + ‖remainder‖ / ‖e‖) := by
      positivity
    simpa [e, he, hNextZero] using hRightNonneg
  · have hePos : 0 < ‖e‖ := by
      exact lt_of_le_of_ne (norm_nonneg e) (by simpa [eq_comm] using he)
    have hCorrectionAction :
        ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e‖ ≤
          ‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ :=
      matrix_toEuclideanLin_le_norm_mul (leastSquaresCorrectionMatrix r (x k)) e
    have hMuAction :
        ‖μ k • e‖ = μ k * ‖e‖ := by
      rw [norm_smul, Real.norm_of_nonneg hMuNonneg]
    have hBracketNorm :
        ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e + remainder‖ ≤
          ‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖ := by
      have hSubNorm :
          ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e‖ ≤
            ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e‖ + ‖μ k • e‖ := by
        simpa [sub_eq_add_neg, norm_neg] using
          norm_add_le
            (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e)
            (-(μ k • e))
      calc
        ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e + remainder‖
            ≤ ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e - μ k • e‖ +
                ‖remainder‖ := by
                  exact norm_add_le _ _
        _ ≤ (‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e‖ + ‖μ k • e‖) +
              ‖remainder‖ := by
                simpa [add_assoc, add_left_comm, add_comm] using
                  add_le_add_right hSubNorm ‖remainder‖
        _ = ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e‖ +
              μ k * ‖e‖ + ‖remainder‖ := by
                rw [hMuAction]
        _ ≤ ‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖ := by
              nlinarith [hCorrectionAction]
    have hNumerator :
        ‖x (k + 1) - xStar‖ ≤
          ‖Areg⁻¹‖ *
            (‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖) := by
      -- Take norms once and bound the three source bracket terms separately.
      calc
        ‖x (k + 1) - xStar‖
            = ‖Matrix.toEuclideanLin (Areg⁻¹)
                (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
                  μ k • e + remainder)‖ := by
                    rw [hErrorEq, norm_neg]
        _ ≤ ‖Areg⁻¹‖ *
              ‖Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
                μ k • e + remainder‖ := by
                  exact matrix_toEuclideanLin_le_norm_mul (Areg⁻¹)
                    (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r (x k)) e -
                      μ k • e + remainder)
        _ ≤ ‖Areg⁻¹‖ *
              (‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖) := by
                exact mul_le_mul_of_nonneg_left hBracketNorm (norm_nonneg _)
    have hScale :
        (‖Areg⁻¹‖ *
            (‖leastSquaresCorrectionMatrix r (x k)‖ + μ k + ‖remainder‖ / ‖e‖)) *
          ‖e‖ =
          ‖Areg⁻¹‖ *
            (‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖) := by
      field_simp [hePos.ne']
    -- Divide the numerator estimate by `‖e_k‖ > 0` to recover the source error ratio.
    exact
      (div_le_iff₀ hePos).2 <|
        calc
          ‖x (k + 1) - xStar‖ ≤
              ‖Areg⁻¹‖ *
                (‖leastSquaresCorrectionMatrix r (x k)‖ * ‖e‖ + μ k * ‖e‖ + ‖remainder‖) :=
            hNumerator
          _ =
              (‖Areg⁻¹‖ *
                  (‖leastSquaresCorrectionMatrix r (x k)‖ + μ k + ‖remainder‖ / ‖e‖)) *
                ‖e‖ := by
                  symm
                  exact hScale

/-- Helper for Chapter07 Theorem 7.3.8: in an orthonormal eigenbasis of a Hermitian real matrix,
the Euclidean action scales each coordinate by the corresponding public eigenvalue. -/
private lemma hermitianReprToEuclideanLin_eq_eigenvalueMul
    {A : MatrixN n} (hA : A.IsHermitian) (u : Point n) (i : Fin n) :
    ((hA.eigenvectorBasis.repr (A.toEuclideanLin u)).ofLp i) =
      hA.eigenvalues i * ((hA.eigenvectorBasis.repr u).ofLp i) := by
  -- Move to the eigenbasis once, where the action is diagonal by the spectral theorem.
  simpa [Matrix.IsHermitian.eigenvectorBasis, Matrix.IsHermitian.eigenvalues,
    Matrix.IsHermitian.eigenvalues₀] using
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr hA).eigenvectorBasis_apply_self_apply
      finrank_euclideanSpace u ((Fintype.equivOfCardEq (Fintype.card_fin _)).symm i)

/-- Helper for Chapter07 Theorem 7.3.8: the quadratic form of a Hermitian real matrix is the
weighted sum of its public eigenvalues with the squared eigenbasis coordinates as weights. -/
private lemma hermitianQuadratic_eq_sumEigenvaluesMulSq
    {A : MatrixN n} (hA : A.IsHermitian) (u : Point n) :
    inner ℝ (A.toEuclideanLin u) u =
      ∑ i : Fin n, hA.eigenvalues i * ((hA.eigenvectorBasis.repr u).ofLp i) ^ 2 := by
  let b := hA.eigenvectorBasis
  -- Parseval turns the quadratic form into a diagonal spectral-coordinate sum.
  calc
    inner ℝ (A.toEuclideanLin u) u =
        ∑ i : Fin n, inner ℝ (A.toEuclideanLin u) (b i) * inner ℝ (b i) u := by
          simpa using (OrthonormalBasis.sum_inner_mul_inner b (A.toEuclideanLin u) u).symm
    _ = ∑ i : Fin n, ((b.repr (A.toEuclideanLin u)).ofLp i) * ((b.repr u).ofLp i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [real_inner_comm, ← b.repr_apply_apply (A.toEuclideanLin u) i, b.repr_apply_apply u i]
    _ = ∑ i : Fin n, (hA.eigenvalues i * ((b.repr u).ofLp i)) * ((b.repr u).ofLp i) := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [hermitianReprToEuclideanLin_eq_eigenvalueMul hA u i]
    _ = ∑ i : Fin n, hA.eigenvalues i * ((b.repr u).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          ring

/-- Helper for Chapter07 Theorem 7.3.8: the squared Euclidean norm is the sum of the squared
coordinates in any orthonormal basis. -/
private lemma euclideanNormSq_eq_sumSqCoords
    (b : OrthonormalBasis (Fin n) ℝ (Point n))
    (u : Point n) :
    ‖u‖ ^ 2 = ∑ i : Fin n, ((b.repr u).ofLp i) ^ 2 := by
  -- Parseval with the same vector twice recovers the coordinate expression of `‖u‖²`.
  calc
    ‖u‖ ^ 2 = inner ℝ u u := by rw [real_inner_self_eq_norm_sq]
    _ = ∑ i : Fin n, inner ℝ u (b i) * inner ℝ (b i) u := by
          simpa using (OrthonormalBasis.sum_inner_mul_inner b u u).symm
    _ = ∑ i : Fin n, ((b.repr u).ofLp i) ^ 2 := by
          refine Finset.sum_congr rfl ?_
          intro i _
          rw [real_inner_comm, ← b.repr_apply_apply u i, b.repr_apply_apply u i]
          ring

/-- Helper for Chapter07 Theorem 7.3.8: every public eigenvalue of a Hermitian real matrix lies
between the first and last ordered `eigenvalues₀` entries. -/
private lemma orderedHermitianEndpointBounds
    {A : MatrixN n} (hA : A.IsHermitian) (hn : 0 < n) (i : Fin n) :
    hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ ≤ hA.eigenvalues i ∧
      hA.eigenvalues i ≤ hA.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
  let e : Fin (Fintype.card (Fin n)) ≃ Fin n :=
    Fintype.equivOfCardEq (α := Fin (Fintype.card (Fin n))) (β := Fin n) (by simp)
  let j : Fin (Fintype.card (Fin n)) := e.symm i
  have hEigenvalue : hA.eigenvalues i = hA.eigenvalues₀ j := by
    -- Unfold the public eigenvalue owner once so the endpoint comparison stays on `eigenvalues₀`.
    simp [Matrix.IsHermitian.eigenvalues, e, j]
  constructor
  · have hj_last :
        j ≤ (⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ :
          Fin (Fintype.card (Fin n))) := by
      rw [Fin.le_iff_val_le_val]
      exact Nat.le_pred_of_lt (by simpa using j.isLt)
    rw [hEigenvalue]
    exact hA.eigenvalues₀_antitone hj_last
  · have hzero_le : (⟨0, by simpa using hn⟩ : Fin (Fintype.card (Fin n))) ≤ j := by
      rw [Fin.le_iff_val_le_val]
      simp
    rw [hEigenvalue]
    exact hA.eigenvalues₀_antitone hzero_le

/-- Helper for Chapter07 Theorem 7.3.8: every nonzero Euclidean Rayleigh quotient of a Hermitian
real matrix lies between the first and last ordered `eigenvalues₀` entries. -/
private lemma hermitianRayleigh_mem_Icc_endpoints
    {A : MatrixN n} (hA : A.IsHermitian) (hn : 0 < n)
    (u : Point n) (hu : u ≠ 0) :
    hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ ≤
      inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 ∧
        inner ℝ (A.toEuclideanLin u) u / ‖u‖ ^ 2 ≤
          hA.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
  let b := hA.eigenvectorBasis
  have hNorm :
      ‖u‖ ^ 2 = ∑ i : Fin n, ((b.repr u).ofLp i) ^ 2 :=
    euclideanNormSq_eq_sumSqCoords b u
  have hQuad :
      inner ℝ (A.toEuclideanLin u) u =
        ∑ i : Fin n, hA.eigenvalues i * ((b.repr u).ofLp i) ^ 2 :=
    hermitianQuadratic_eq_sumEigenvaluesMulSq hA u
  have hNormPos : 0 < ‖u‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hu) 2
  have hLowerScaled :
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ * ‖u‖ ^ 2 ≤
        inner ℝ (A.toEuclideanLin u) u := by
    -- Bound each eigenvalue term below by the last ordered endpoint.
    calc
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ * ‖u‖ ^ 2 =
          ∑ i : Fin n,
            hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ *
              ((b.repr u).ofLp i) ^ 2 := by
            rw [hNorm, Finset.mul_sum]
      _ ≤ ∑ i : Fin n, hA.eigenvalues i * ((b.repr u).ofLp i) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => by
              have hBound := (orderedHermitianEndpointBounds hA hn i).1
              nlinarith [hBound, sq_nonneg ((b.repr u).ofLp i)]
      _ = inner ℝ (A.toEuclideanLin u) u := hQuad.symm
  have hUpperScaled :
      inner ℝ (A.toEuclideanLin u) u ≤
        hA.eigenvalues₀ ⟨0, by simpa using hn⟩ * ‖u‖ ^ 2 := by
    -- The same pointwise comparison bounds the quadratic form above by the first endpoint.
    calc
      inner ℝ (A.toEuclideanLin u) u =
          ∑ i : Fin n, hA.eigenvalues i * ((b.repr u).ofLp i) ^ 2 := hQuad
      _ ≤ ∑ i : Fin n,
            hA.eigenvalues₀ ⟨0, by simpa using hn⟩ * ((b.repr u).ofLp i) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => by
              have hBound := (orderedHermitianEndpointBounds hA hn i).2
              nlinarith [hBound, sq_nonneg ((b.repr u).ofLp i)]
      _ = hA.eigenvalues₀ ⟨0, by simpa using hn⟩ * ‖u‖ ^ 2 := by
            rw [hNorm, Finset.mul_sum]
  constructor
  · exact (le_div_iff₀ hNormPos).2 (by simpa [mul_comm] using hLowerScaled)
  · exact (div_le_iff₀ hNormPos).2 (by simpa [mul_comm] using hUpperScaled)

/-- Helper for Chapter07 Theorem 7.3.8: combine an absolute upper bound `a ≤ M * c` and a lower
bound `l * c ≤ b` into the ratio comparison `a ≤ (M / l) * b` when `l > 0`. -/
private lemma abs_le_ratio_mul_of_bounds
    {a b c l M : ℝ}
    (hM_nonneg : 0 ≤ M)
    (hl_pos : 0 < l)
    (ha : a ≤ M * c)
    (hb : l * c ≤ b) :
    a ≤ (M / l) * b := by
  have hRatio_nonneg : 0 ≤ M / l := by positivity
  have hScaled : (M / l) * (l * c) ≤ (M / l) * b :=
    mul_le_mul_of_nonneg_left hb hRatio_nonneg
  have hRewrite : (M / l) * (l * c) = M * c := by
    field_simp [hl_pos.ne']
  -- The common scale `c` lets the ratio absorb the lower bound on `b`.
  nlinarith [ha, hScaled, hRewrite]

/-- Helper for Chapter07 Theorem 7.3.8: the correction quadratic form at `xStar` is bounded in
absolute value by the source local-rate ratio times the Gauss-Newton quadratic form. -/
private lemma correctionQuadratic_abs_le_localRateRatio
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (y : Point n) :
    |inner ℝ (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r xStar) y) y| ≤
      levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm *
        inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) y) y := by
  by_cases hy : y = 0
  · subst hy
    simp
  let hS : (leastSquaresCorrectionMatrix r xStar).IsHermitian :=
    (isHermitian_iff_isSymm).2 hCorrectionSymm
  let l : ℝ :=
    (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
      ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
  let M : ℝ :=
    max
      |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
      |hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩|
  let qA : ℝ := inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) y) y
  let qS : ℝ := inner ℝ (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r xStar) y) y
  have hNormPos : 0 < ‖y‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hGaussLower :
      l ≤ qA / ‖y‖ ^ 2 := by
    simpa [l, qA, gaussNewtonNormalMatrix_eq] using
      (hermitianRayleigh_mem_Icc_endpoints
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)) hn y hy).1
  have hGaussScaled : l * ‖y‖ ^ 2 ≤ qA := by
    exact (le_div_iff₀ hNormPos).1 hGaussLower
  have hCorrectionLower :
      hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ ≤
        qS / ‖y‖ ^ 2 := by
    simpa [hS, qS] using (hermitianRayleigh_mem_Icc_endpoints hS hn y hy).1
  have hCorrectionUpper :
      qS / ‖y‖ ^ 2 ≤ hS.eigenvalues₀ ⟨0, by simpa using hn⟩ := by
    simpa [hS, qS] using (hermitianRayleigh_mem_Icc_endpoints hS hn y hy).2
  have hM_nonneg : 0 ≤ M := by
    positivity
  have hl_pos : 0 < l := by
    dsimp [l]
    simpa using hGram_smallest_pos
  have hZeroIndex : 0 < Fintype.card (Fin n) := by
    simpa using hn
  have hTopIndex : n - 1 < Fintype.card (Fin n) := by
    simpa using Nat.sub_lt hn (Nat.succ_pos 0)
  have hLeftEndpoint_lower :
      -M ≤ hS.eigenvalues₀ ⟨n - 1, hTopIndex⟩ := by
    have hAbs :
        |hS.eigenvalues₀ ⟨n - 1, hTopIndex⟩| ≤ M := by
      exact
        le_max_right
          |hS.eigenvalues₀ ⟨0, hZeroIndex⟩|
          |hS.eigenvalues₀ ⟨n - 1, hTopIndex⟩|
    exact (abs_le.mp hAbs).1
  have hRightEndpoint_upper :
      hS.eigenvalues₀ ⟨0, hZeroIndex⟩ ≤ M := by
    have hAbs :
        |hS.eigenvalues₀ ⟨0, hZeroIndex⟩| ≤ M := by
      exact
        le_max_left
          |hS.eigenvalues₀ ⟨0, hZeroIndex⟩|
          |hS.eigenvalues₀ ⟨n - 1, hTopIndex⟩|
    exact (abs_le.mp hAbs).2
  have hRayleighLower : -M ≤ qS / ‖y‖ ^ 2 := by
    exact le_trans hLeftEndpoint_lower hCorrectionLower
  have hRayleighUpper : qS / ‖y‖ ^ 2 ≤ M := by
    exact le_trans hCorrectionUpper hRightEndpoint_upper
  have hRayleighLowerScaled : -(M * ‖y‖ ^ 2) ≤ qS := by
    have hScaled :
        (-M) * ‖y‖ ^ 2 ≤ (qS / ‖y‖ ^ 2) * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hRayleighLower (le_of_lt hNormPos)
    have hCancel : (qS / ‖y‖ ^ 2) * ‖y‖ ^ 2 = qS := by
      field_simp [hNormPos.ne']
    nlinarith [hScaled, hCancel]
  have hRayleighUpperScaled : qS ≤ M * ‖y‖ ^ 2 := by
    have hScaled :
        (qS / ‖y‖ ^ 2) * ‖y‖ ^ 2 ≤ M * ‖y‖ ^ 2 :=
      mul_le_mul_of_nonneg_right hRayleighUpper (le_of_lt hNormPos)
    have hCancel : (qS / ‖y‖ ^ 2) * ‖y‖ ^ 2 = qS := by
      field_simp [hNormPos.ne']
    nlinarith [hScaled, hCancel]
  have hCorrectionAbs : |qS| ≤ M * ‖y‖ ^ 2 := by
    exact abs_le.2 ⟨hRayleighLowerScaled, hRayleighUpperScaled⟩
  -- Compare the correction and Gauss-Newton quadratic forms through the common `‖y‖²` scale.
  rw [levenbergMarquardtLocalRateRatio_eq]
  exact
    abs_le_ratio_mul_of_bounds hM_nonneg hl_pos hCorrectionAbs hGaussScaled

/-- Helper for Chapter07 Theorem 7.3.8: a Hermitian matrix acts with operator norm bounded by
the maximum absolute value of its ordered endpoint eigenvalues. -/
private lemma hermitian_toEuclideanLin_norm_le_endpointMaxAbs
    {A : MatrixN n} (hA : A.IsHermitian) (hn : 0 < n) (u : Point n) :
    ‖Matrix.toEuclideanLin A u‖ ≤
      max |hA.eigenvalues₀ ⟨0, by simpa using hn⟩|
        |hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| * ‖u‖ := by
  let b := hA.eigenvectorBasis
  let M : ℝ :=
    max |hA.eigenvalues₀ ⟨0, by simpa using hn⟩|
      |hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩|
  have hNormAu :
      ‖Matrix.toEuclideanLin A u‖ ^ 2 =
        ∑ i : Fin n, ((b.repr (Matrix.toEuclideanLin A u)).ofLp i) ^ 2 :=
    euclideanNormSq_eq_sumSqCoords b (Matrix.toEuclideanLin A u)
  have hNormU :
      ‖u‖ ^ 2 = ∑ i : Fin n, ((b.repr u).ofLp i) ^ 2 :=
    euclideanNormSq_eq_sumSqCoords b u
  have hZeroIndex : 0 < Fintype.card (Fin n) := by
    simpa using hn
  have hTopIndex : n - 1 < Fintype.card (Fin n) := by
    simpa using Nat.sub_lt hn (Nat.succ_pos 0)
  have hEigenAbs :
      ∀ i : Fin n, |hA.eigenvalues i| ≤ M := by
    intro i
    have hLower := (orderedHermitianEndpointBounds hA hn i).1
    have hUpper := (orderedHermitianEndpointBounds hA hn i).2
    have hLeftEndpoint :
        -M ≤ hA.eigenvalues₀ ⟨n - 1, hTopIndex⟩ := by
      have hAbs :
          |hA.eigenvalues₀ ⟨n - 1, hTopIndex⟩| ≤ M := by
        exact
          le_max_right
            |hA.eigenvalues₀ ⟨0, hZeroIndex⟩|
            |hA.eigenvalues₀ ⟨n - 1, hTopIndex⟩|
      exact (abs_le.mp hAbs).1
    have hRightEndpoint :
        hA.eigenvalues₀ ⟨0, hZeroIndex⟩ ≤ M := by
      have hAbs :
          |hA.eigenvalues₀ ⟨0, hZeroIndex⟩| ≤ M := by
        exact
          le_max_left
            |hA.eigenvalues₀ ⟨0, hZeroIndex⟩|
            |hA.eigenvalues₀ ⟨n - 1, hTopIndex⟩|
      exact (abs_le.mp hAbs).2
    exact abs_le.2 ⟨le_trans hLeftEndpoint hLower, le_trans hUpper hRightEndpoint⟩
  have hNormSqBound :
      ‖Matrix.toEuclideanLin A u‖ ^ 2 ≤ M ^ 2 * ‖u‖ ^ 2 := by
    calc
      ‖Matrix.toEuclideanLin A u‖ ^ 2
          = ∑ i : Fin n, ((b.repr (Matrix.toEuclideanLin A u)).ofLp i) ^ 2 := hNormAu
      _ = ∑ i : Fin n, (hA.eigenvalues i * ((b.repr u).ofLp i)) ^ 2 := by
            refine Finset.sum_congr rfl ?_
            intro i _
            rw [hermitianReprToEuclideanLin_eq_eigenvalueMul hA u i]
          _ ≤ ∑ i : Fin n, M ^ 2 * ((b.repr u).ofLp i) ^ 2 := by
            exact Finset.sum_le_sum fun i _ => by
              have hAbs := hEigenAbs i
              have hM_nonneg : 0 ≤ M := by
                dsimp [M]
                positivity
              have hEigSq : (hA.eigenvalues i) ^ 2 ≤ M ^ 2 := by
                have hAbsSq : |hA.eigenvalues i| ^ 2 ≤ M ^ 2 := by
                  exact sq_le_sq.mpr (by simpa [abs_of_nonneg hM_nonneg] using hAbs)
                simpa [sq_abs, pow_two] using hAbsSq
              have hCoordSq : 0 ≤ ((b.repr u).ofLp i) ^ 2 := by positivity
              nlinarith [hEigSq, hCoordSq]
      _ = M ^ 2 * ‖u‖ ^ 2 := by
            rw [hNormU, Finset.mul_sum]
  -- Take square roots after bounding both squared norms by the same nonnegative scalar.
  have hNonneg : 0 ≤ M * ‖u‖ := by positivity
  nlinarith [hNormSqBound, hNonneg, norm_nonneg (Matrix.toEuclideanLin A u)]

/-- Helper for Chapter07 Theorem 7.3.8: the inverse Gauss-Newton matrix at `xStar` has operator
norm bounded by the reciprocal of the positive smallest public eigenvalue. -/
private lemma inverse_gaussNewtonNormalMatrix_norm_le_invSmallestEigenvalue
    (hn : 0 < n)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) :
    ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ ≤
      ((isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)⁻¹ := by
  let A : MatrixN n := gaussNewtonNormalMatrix r xStar
  let l : ℝ :=
    (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
      ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
  have hl_pos : 0 < l := by
    dsimp [l]
    simpa using hGram_smallest_pos
  have hLower :
      ∀ u : Point n, l * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (Matrix.toEuclideanLin A u) u := by
    intro u
    by_cases hu : u = 0
    · -- The zero vector contributes zero on both sides of the quadratic lower bound.
      simp [hu]
    · have hRayleigh :
          l ≤ inner ℝ (Matrix.toEuclideanLin A u) u / ‖u‖ ^ (2 : ℕ) := by
        simpa [A, l, gaussNewtonNormalMatrix_eq] using
          (hermitianRayleigh_mem_Icc_endpoints
            (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)) hn u hu).1
      have hNormSq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
        exact pow_pos (norm_pos_iff.mpr hu) 2
      exact (le_div_iff₀ hNormSq_pos).1 hRayleigh
  have hAPosDef : A.PosDef :=
    gaussNewtonNormalMatrix_posDef_of_smallestEigenvalue_pos
      (r := r) (xStar := xStar) hn hGram_smallest_pos
  letI := hAPosDef.isUnit.invertible
  have hInvApply :
      ∀ v : Point n, ‖Matrix.toEuclideanLin (A⁻¹) v‖ ≤ l⁻¹ * ‖v‖ := by
    intro v
    let u : Point n := Matrix.toEuclideanLin (A⁻¹) v
    by_cases hu : u = 0
    · -- The inverse-action estimate is trivial on the zero vector.
      have hNonneg : 0 ≤ l⁻¹ * ‖v‖ := by positivity
      simpa [u, hu] using hNonneg
    have hAu : Matrix.toEuclideanLin A u = v := by
      -- Cancel the inverse once at the matrix-action layer before taking norms.
      dsimp [u]
      rw [toEuclideanLin_mul_apply]
      simp
    have hBound :
        l * ‖u‖ ^ (2 : ℕ) ≤ ‖v‖ * ‖u‖ := by
      calc
        l * ‖u‖ ^ (2 : ℕ) ≤ inner ℝ (Matrix.toEuclideanLin A u) u := hLower u
        _ = inner ℝ v u := by rw [hAu]
        _ ≤ ‖v‖ * ‖u‖ := real_inner_le_norm _ _
    have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hLinear : l * ‖u‖ ≤ ‖v‖ := by
      nlinarith
    have hDiv : ‖u‖ ≤ ‖v‖ / l := by
      exact (le_div_iff₀ hl_pos).2 (by simpa [mul_comm] using hLinear)
    simpa [u, div_eq_mul_inv, mul_comm] using hDiv
  -- Route correction: use the pointwise inverse-action bound first, then package it by the
  -- continuous-linear-map operator norm.
  rw [← Matrix.l2_opNorm_toEuclideanCLM (A⁻¹)]
  exact
    ContinuousLinearMap.opNorm_le_bound
      ((Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) (A⁻¹))
      (by positivity) hInvApply

/-- Helper for Chapter07 Theorem 7.3.8: the Euclidean linear operator attached to a Hermitian
matrix has operator norm bounded by the maximum absolute value of its ordered endpoint eigenvalues.
-/
private lemma hermitianToEuclideanCLM_norm_le_endpointMaxAbs
    {A : MatrixN n} (hA : A.IsHermitian) (hn : 0 < n) :
    ‖((Matrix.toEuclideanCLM :
        Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) A)‖ ≤
      max |hA.eigenvalues₀ ⟨0, by simpa using hn⟩|
        |hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| := by
  let M : ℝ :=
    max |hA.eigenvalues₀ ⟨0, by simpa using hn⟩|
      |hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩|
  have hApply :
      ∀ u : Point n, ‖Matrix.toEuclideanLin A u‖ ≤ M * ‖u‖ := by
    intro u
    simpa [M] using hermitian_toEuclideanLin_norm_le_endpointMaxAbs (A := A) hA hn u
  have hCLM :
      ‖((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n) A)‖ ≤ M := by
    exact
      ContinuousLinearMap.opNorm_le_bound
        ((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
          A)
        (by positivity) hApply
  simpa [M, Matrix.l2_opNorm_toEuclideanCLM] using hCLM

/-- Helper for Chapter07 Theorem 7.3.8: the correction matrix norm at `xStar` is bounded by the
maximum absolute value of its ordered endpoint eigenvalues. -/
private lemma leastSquaresCorrectionMatrix_norm_le_endpointMaxAbs
    (hn : 0 < n)
    (hS : (leastSquaresCorrectionMatrix r xStar).IsHermitian) :
    ‖leastSquaresCorrectionMatrix r xStar‖ ≤
      max
        |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
        |hS.eigenvalues₀
            ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| := by
  have hCorrectionNormCLM :
      ‖((Matrix.toEuclideanCLM :
          Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
          (leastSquaresCorrectionMatrix r xStar))‖ ≤
        max |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
          |hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| := by
    simpa [hS] using
      hermitianToEuclideanCLM_norm_le_endpointMaxAbs
        (A := leastSquaresCorrectionMatrix r xStar) hS hn
  simpa [Matrix.l2_opNorm_toEuclideanCLM] using hCorrectionNormCLM

/-- Helper for Chapter07 Theorem 7.3.8: the inverse Gauss-Newton norm and the correction-matrix
norm are jointly bounded by the reciprocal smallest endpoint eigenvalue times the correction
endpoint maximum. -/
private lemma inverseCorrection_norm_le_endpointRatio
    (hn : 0 < n)
    (hS : (leastSquaresCorrectionMatrix r xStar).IsHermitian)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) :
    ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖leastSquaresCorrectionMatrix r xStar‖ ≤
      ((isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)⁻¹ *
        max |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
          |hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| := by
  have hInvNorm :
      ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ ≤
        ((isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)⁻¹ :=
    inverse_gaussNewtonNormalMatrix_norm_le_invSmallestEigenvalue
      (r := r) (xStar := xStar) hn hGram_smallest_pos
  have hCorrectionNorm :
      ‖leastSquaresCorrectionMatrix r xStar‖ ≤
        max |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
          |hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| := by
    simpa using
      leastSquaresCorrectionMatrix_norm_le_endpointMaxAbs
        (r := r) (xStar := xStar) hn hS
  exact mul_le_mul hInvNorm hCorrectionNorm (norm_nonneg _) (by positivity)

/-- Helper for Chapter07 Theorem 7.3.8: the inverse-correction norm product is bounded by the raw
endpoint spectral quotient attached to the Hermitian correction matrix. -/
private lemma inverseCorrection_norm_le_localRateRatio_of_isHermitian
    (hn : 0 < n)
    (hS : (leastSquaresCorrectionMatrix r xStar).IsHermitian)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) :
    ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖leastSquaresCorrectionMatrix r xStar‖ ≤
      max |hS.eigenvalues₀ ⟨0, by simpa using hn⟩|
          |hS.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩| /
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩ := by
  simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    inverseCorrection_norm_le_endpointRatio
      (r := r) (xStar := xStar) hn hS hGram_smallest_pos

/-- Helper for Chapter07 Theorem 7.3.8: the spectral gap
`1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm > 0` makes the least-squares
Hessian at `xStar` positive in every nonzero direction. -/
private lemma leastSquaresIteratedFDerivPosAtLimit
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1) :
    ∀ y : Point n, y ≠ 0 →
      0 < (iteratedFDeriv ℝ 2 (nonlinearLeastSquaresObjective r) xStar) ![y, y] := by
  let f := nonlinearLeastSquaresObjective r
  have hObjectiveC2 : ContDiffAt ℝ 2 f xStar := by
    -- Reuse the source formula `f(x) = (1 / 2) * ‖r x‖²` at the point `xStar`.
    exact ((contDiffAt_const.mul (hResidualC2.norm_sq (𝕜 := ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ nonlinearLeastSquaresObjective_eq_half_norm_sq r y)
  intro y hy
  let qA : ℝ := inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) y) y
  let qS : ℝ := inner ℝ (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r xStar) y) y
  have hNormPos : 0 < ‖y‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hGaussLower :
      ((isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) ≤
        qA / ‖y‖ ^ 2 := by
    simpa [qA, gaussNewtonNormalMatrix_eq] using
      (hermitianRayleigh_mem_Icc_endpoints
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)) hn y hy).1
  have hGaussScaled :
      ((isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
        ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩) *
        ‖y‖ ^ 2 ≤ qA := by
    exact (le_div_iff₀ hNormPos).1 hGaussLower
  have hGaussPos : 0 < qA := by
    -- The positive smallest eigenvalue forces the Gauss-Newton quadratic form to be positive.
    nlinarith [hGram_smallest_pos, hGaussScaled]
  have hCorrectionAbs :
      |qS| ≤ levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm * qA := by
    simpa [qA, qS] using
      correctionQuadratic_abs_le_localRateRatio
        (r := r) (xStar := xStar) hn hCorrectionSymm hGram_smallest_pos y
  have hHessianQuadraticPos :
      0 < inner ℝ (Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y) y := by
    have hSplit :
        inner ℝ (Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y) y = qA + qS := by
      -- Expand `G(xStar) = J(xStar)ᵀ J(xStar) + S(xStar)` exactly once.
      have hAddApply :
          Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y =
            Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) y +
              Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r xStar) y := by
        apply WithLp.ofLp_injective
        simp [leastSquaresHessianMatrix, gaussNewtonNormalMatrix_eq,
          Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal))]
      rw [hAddApply]
      simp [qA, qS, inner_add_left]
    have hCorrectionLower := (abs_le.mp hCorrectionAbs).1
    have hSumPos : 0 < qA + qS := by
      nlinarith [hGaussPos, hCorrectionLower, hRate_lt_one]
    simpa [hSplit] using hSumPos
  have hToLin :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) =
        (hessianAt f xStar).toLinearMap := by
    have hHessianEq :
        hessianMatrixAt f xStar = leastSquaresHessianMatrix r xStar := by
      simpa using leastSquaresObjective_hessianMatrix_eq (r := r) (x := xStar) hResidualC2
    calc
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar)
          = ((Matrix.toEuclideanCLM :
              Matrix (Fin n) (Fin n) ℝ ≃⋆ₐ[ℝ] Point n →L[ℝ] Point n)
              (leastSquaresHessianMatrix r xStar) : Point n →ₗ[ℝ] Point n) := by
                symm
                exact
                  Matrix.coe_toEuclideanCLM_eq_toEuclideanLin
                    (leastSquaresHessianMatrix r xStar)
      _ = (hessianAt f xStar).toLinearMap := by
            rw [← hHessianEq]
            exact
              congrArg ContinuousLinearMap.toLinearMap (toEuclideanCLM_hessianMatrixAt f xStar)
  have hIteratedEq :
      (iteratedFDeriv ℝ 2 f xStar) ![y, y] =
        inner ℝ y (Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y) := by
    calc
      (iteratedFDeriv ℝ 2 f xStar) ![y, y]
          = hessianQuadraticAt f xStar y := by
              symm
              exact hessianQuadraticAt_eq_iteratedFDeriv_diag_of_contDiffAt
                (f := f) (x := xStar) (y := y) hObjectiveC2
      _ = inner ℝ y ((hessianAt f xStar).toLinearMap y) := by
            rfl
      _ = inner ℝ y (Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y) := by
            rw [hToLin]
  -- Route correction: after freezing the quadratic-form bridge, the Chapter 1 transport to
  -- `iteratedFDeriv` is a short rewrite rather than another spectral calculation.
  have hQuadraticPos' :
      0 < inner ℝ y (Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y) := by
    simpa [real_inner_comm] using hHessianQuadraticPos
  rw [hIteratedEq]
  exact hQuadraticPos'

/-- Helper for Chapter07 Theorem 7.3.8: the frozen Armijo model matrix
`((1 / 2 - run.σ) • A_*) - (1 / 2) • S_*` is uniformly positive because the endpoint correction
quadratic form is dominated by the source local-rate ratio `τ = M / l`. -/
private lemma armijoModelQuadratic_limit_lowerBound
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2) :
    ∃ c > 0, ∀ y : Point n,
      c * ‖y‖ ^ 2 ≤
        inner ℝ
          (Matrix.toEuclideanLin
            (((1 / 2 - run.σ) • gaussNewtonNormalMatrix r xStar) -
              ((1 / 2 : ℝ) • leastSquaresCorrectionMatrix r xStar)) y)
          y := by
  let τ : ℝ := levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm
  let _ := hRate_lt_one
  let l : ℝ :=
    (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
      ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩
  let c : ℝ := (((1 : ℝ) - τ) / 2 - run.σ) * l
  have hl_pos : 0 < l := by
    dsimp [l]
    simpa using hGram_smallest_pos
  have hCoeffPos : 0 < ((1 : ℝ) - τ) / 2 - run.σ := by
    -- The source Armijo coefficient lies strictly below the spectral threshold.
    dsimp [τ]
    linarith
  refine ⟨c, mul_pos hCoeffPos hl_pos, ?_⟩
  intro y
  by_cases hy : y = 0
  · -- The zero direction contributes zero on both sides of the frozen quadratic bound.
    simp [c, hy]
  let qA : ℝ := inner ℝ (Matrix.toEuclideanLin (gaussNewtonNormalMatrix r xStar) y) y
  let qS : ℝ := inner ℝ (Matrix.toEuclideanLin (leastSquaresCorrectionMatrix r xStar) y) y
  have hNormPos : 0 < ‖y‖ ^ 2 := by
    exact pow_pos (norm_pos_iff.mpr hy) 2
  have hGaussLower :
      l ≤ qA / ‖y‖ ^ 2 := by
    simpa [l, qA, gaussNewtonNormalMatrix_eq] using
      (hermitianRayleigh_mem_Icc_endpoints
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)) hn y hy).1
  have hGaussScaled : l * ‖y‖ ^ 2 ≤ qA := by
    exact (le_div_iff₀ hNormPos).1 hGaussLower
  have hCorrectionAbs : |qS| ≤ τ * qA := by
    simpa [τ, qA, qS] using
      correctionQuadratic_abs_le_localRateRatio
        (r := r) (xStar := xStar) hn hCorrectionSymm hGram_smallest_pos y
  have hCorrectionUpper : qS ≤ τ * qA := (abs_le.mp hCorrectionAbs).2
  have hModel :
      inner ℝ
          (Matrix.toEuclideanLin
            (((1 / 2 - run.σ) • gaussNewtonNormalMatrix r xStar) -
              ((1 / 2 : ℝ) • leastSquaresCorrectionMatrix r xStar)) y)
          y =
        (1 / 2 - run.σ) * qA - (1 / 2 : ℝ) * qS := by
    -- Expand the frozen model once into its Gauss-Newton and correction quadratic pieces.
    simp [qA, qS, inner_sub_left, real_inner_smul_left]
  have hLower :
      c * ‖y‖ ^ 2 ≤
        (1 / 2 - run.σ) * qA - (1 / 2 : ℝ) * qS := by
    dsimp [c, τ]
    nlinarith [hGaussScaled, hCorrectionUpper]
  rw [hModel]
  exact hLower

/-- Helper for Chapter07 Theorem 7.3.8: on a small ball around `xStar`, continuity of the
Hessian field gives a uniform quadratic bound for the difference between the local Hessian and
the frozen Hessian at `xStar`. -/
private lemma hessianQuadratic_close_on_ball
    (hResidualC2 : ContDiffAt ℝ 2 r xStar) :
    ∀ ⦃η : ℝ⦄, 0 < η →
      ∃ δ > 0, ∀ ⦃z : Point n⦄, z ∈ Metric.ball xStar δ → ∀ u : Point n,
        |inner ℝ u
            (((hessianAt (nonlinearLeastSquaresObjective r) z) -
                (hessianAt (nonlinearLeastSquaresObjective r) xStar)) u)| ≤
          η * ‖u‖ ^ 2 := by
  intro η hη
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  have hObjectiveC2 :
      ContDiffAt ℝ 2 f xStar :=
    nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
      (r := r) (xStar := xStar) hResidualC2
  have hNormTendsto :
      Tendsto
        (fun z : Point n ↦ ‖hessianAt f z - hessianAt f xStar‖)
        (nhds xStar)
        (nhds 0) := by
    -- Move the continuous Hessian field to the operator-norm difference at the frozen endpoint.
    have hSub :
        ContinuousAt (fun z : Point n ↦ hessianAt f z - hessianAt f xStar) xStar := by
      exact
        (continuousAt_hessianAt_of_contDiffAt (f := f) (x := xStar) hObjectiveC2).sub
          continuousAt_const
    simpa using hSub.norm.tendsto
  have hNormSmall :
      {z : Point n | ‖hessianAt f z - hessianAt f xStar‖ < η} ∈ nhds xStar := by
    have hEventually :
        ∀ᶠ z : Point n in nhds xStar, ‖hessianAt f z - hessianAt f xStar‖ < η := by
      simpa [Metric.mem_ball, dist_eq_norm] using
        hNormTendsto.eventually (Metric.ball_mem_nhds 0 hη)
    exact hEventually
  rcases Metric.mem_nhds_iff.mp hNormSmall with ⟨δ, hδ_pos, hδ_small⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro z hz u
  have hz_small : ‖hessianAt f z - hessianAt f xStar‖ < η := hδ_small hz
  have hApply :
      ‖((hessianAt f z - hessianAt f xStar) u)‖ ≤
        ‖hessianAt f z - hessianAt f xStar‖ * ‖u‖ := by
    exact (hessianAt f z - hessianAt f xStar).le_opNorm u
  -- Bound the quadratic defect by first applying the operator norm and then freezing the
  -- neighborhood bound `‖H(z) - H(xStar)‖ ≤ η`.
  calc
    |inner ℝ u (((hessianAt f z - hessianAt f xStar) u))|
        ≤ ‖u‖ * ‖((hessianAt f z - hessianAt f xStar) u)‖ := by
          exact abs_real_inner_le_norm _ _
    _ ≤ ‖u‖ * (‖hessianAt f z - hessianAt f xStar‖ * ‖u‖) := by
          exact mul_le_mul_of_nonneg_left hApply (norm_nonneg _)
    _ = ‖hessianAt f z - hessianAt f xStar‖ * ‖u‖ ^ 2 := by
          rw [pow_two]
          ring
    _ ≤ η * ‖u‖ ^ 2 := by
          exact mul_le_mul_of_nonneg_right (le_of_lt hz_small) (sq_nonneg ‖u‖)

/-- Helper for Chapter07 Theorem 7.3.8: once a full trial segment stays inside a `C²` ball, the
Taylor remainder integral is bounded above by the frozen Hessian quadratic form at `xStar` plus
the uniform local Hessian-defect term. -/
private lemma armijoTraceIntegral_upper_on_ball
    {δ η : ℝ} {x0 s : Point n}
    (hBallC2 :
      ContDiffOn ℝ 2 (nonlinearLeastSquaresObjective r) (Metric.ball xStar δ))
    (hSegment : segment ℝ x0 (x0 + s) ⊆ Metric.ball xStar δ)
    (hQuadratic :
      ∀ ⦃z : Point n⦄, z ∈ Metric.ball xStar δ →
        |inner ℝ s
            (((hessianAt (nonlinearLeastSquaresObjective r) z) -
                (hessianAt (nonlinearLeastSquaresObjective r) xStar)) s)| ≤
          η * ‖s‖ ^ 2) :
    ∫ t in (0 : ℝ)..1,
        (1 - t) *
          inner ℝ s
            ((fderiv ℝ (gradient (nonlinearLeastSquaresObjective r)) (x0 + t • s)) s) ≤
      (1 / 2 : ℝ) *
          inner ℝ s
            ((hessianAt (nonlinearLeastSquaresObjective r) xStar) s) +
        (η / 2) * ‖s‖ ^ 2 := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  have hcore :
      ContinuousOn
        (fun t : ℝ ↦ inner ℝ s ((hessianAt f (x0 + t • s)) s))
        (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    have hz :
        x0 + t • s ∈ Metric.ball xStar δ := by
      have hSegmentOne : segment ℝ x0 (x0 + (1 : ℝ) • s) ⊆ Metric.ball xStar δ := by
        simpa [one_smul] using hSegment
      have hMapsTo := unit_interval_trace_mapsTo_domain x0 s 1 hSegmentOne
      have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using ht
      simpa [one_smul, mul_one] using hMapsTo ht'
    have hC2t : ContDiffAt ℝ 2 f (x0 + t • s) :=
      hBallC2.contDiffAt (Metric.isOpen_ball.mem_nhds hz)
    have hTraceCont :
        ContinuousAt (fun z : Point n ↦ inner ℝ s ((hessianAt f z) s)) (x0 + t • s) := by
      -- Restrict the continuous Hessian field to the fixed trial direction `s`.
      exact
        ContinuousAt.inner continuousAt_const
          ((continuousAt_hessianAt_of_contDiffAt (f := f) (x := x0 + t • s) hC2t).clm_apply
            continuousAt_const)
    have hPath : Continuous (fun u : ℝ ↦ x0 + u • s) := by
      continuity
    have hPathAt : ContinuousAt (fun u : ℝ ↦ x0 + u • s) t := hPath.continuousAt
    change
      ContinuousWithinAt
        ((fun z : Point n ↦ inner ℝ s ((hessianAt f z) s)) ∘ fun u : ℝ ↦ x0 + u • s)
        (Set.Icc (0 : ℝ) 1) t
    have hCompAt :
        ContinuousAt
          ((fun z : Point n ↦ inner ℝ s ((hessianAt f z) s)) ∘
            fun u : ℝ ↦ x0 + u • s)
          t := by
      exact ContinuousAt.comp hTraceCont hPathAt
    exact hCompAt.continuousWithinAt
  have hweight : ContinuousOn (fun t : ℝ ↦ 1 - t) (Set.Icc (0 : ℝ) 1) := by
    intro t ht
    exact (continuous_const.sub continuous_id).continuousAt.continuousWithinAt
  have hweighted_int :
      IntervalIntegrable
        (fun t : ℝ ↦ (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s))
        MeasureTheory.volume 0 1 := by
    exact (hweight.mul hcore).intervalIntegrable_of_Icc zero_le_one
  have hupper_int :
      IntervalIntegrable
        (fun t : ℝ ↦
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2))
        MeasureTheory.volume 0 1 := by
    exact ((continuous_const.sub continuous_id).mul continuous_const).intervalIntegrable 0 1
  have hpointwise :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) := by
    intro t ht
    have ht_nonneg : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
    have hz :
        x0 + t • s ∈ Metric.ball xStar δ := by
      have hSegmentOne : segment ℝ x0 (x0 + (1 : ℝ) • s) ⊆ Metric.ball xStar δ := by
        simpa [one_smul] using hSegment
      have hMapsTo := unit_interval_trace_mapsTo_domain x0 s 1 hSegmentOne
      have ht' : t ∈ Set.uIcc (0 : ℝ) 1 := by
        simpa [Set.uIcc_of_le zero_le_one] using ht
      simpa [one_smul, mul_one] using hMapsTo ht'
    have hUpperDiff :
        inner ℝ s (((hessianAt f (x0 + t • s)) - (hessianAt f xStar)) s) ≤
          η * ‖s‖ ^ 2 := by
      exact (abs_le.mp (hQuadratic hz)).2
    have hUpper :
        inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
          inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2 := by
      have hSplit :
          inner ℝ s (((hessianAt f (x0 + t • s)) - (hessianAt f xStar)) s) =
            inner ℝ s ((hessianAt f (x0 + t • s)) s) -
              inner ℝ s ((hessianAt f xStar) s) := by
        rw [_root_.sub_apply, inner_sub_right]
      linarith
    exact mul_le_mul_of_nonneg_left hUpper ht_nonneg
  have hmono :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) ≤
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) := by
    exact intervalIntegral.integral_mono_on zero_le_one hweighted_int hupper_int hpointwise
  have hweight_eval :
      ∫ t in (0 : ℝ)..1,
        (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) =
        (1 / 2 : ℝ) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) := by
    have hconst : IntervalIntegrable (fun _ : ℝ ↦ (1 : ℝ)) MeasureTheory.volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hid : IntervalIntegrable (fun t : ℝ ↦ t) MeasureTheory.volume 0 1 :=
      continuous_id.intervalIntegrable 0 1
    -- Integrate the affine weight exactly once, then leave the frozen quadratic term outside.
    rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_sub hconst hid,
      intervalIntegral.integral_const, integral_id]
    ring
  calc
    ∫ t in (0 : ℝ)..1,
        (1 - t) * inner ℝ s ((fderiv ℝ (gradient f) (x0 + t • s)) s)
        = ∫ t in (0 : ℝ)..1,
            (1 - t) * inner ℝ s ((hessianAt f (x0 + t • s)) s) := by
              simp [hessianAt]
    _ ≤ ∫ t in (0 : ℝ)..1,
          (1 - t) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) := hmono
    _ = (1 / 2 : ℝ) * (inner ℝ s ((hessianAt f xStar) s) + η * ‖s‖ ^ 2) := hweight_eval
    _ = (1 / 2 : ℝ) * inner ℝ s ((hessianAt f xStar) s) + (η / 2) * ‖s‖ ^ 2 := by
          ring

/-- Helper for Chapter07 Theorem 7.3.8: exponent `0` eventually satisfies the Armijo
sufficient-decrease test because the exact full-step Taylor gap is bounded below by the varying
positive model matrix minus a small quadratic segment error. -/
private lemma eventuallyArmijoAcceptsExponentZero
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    ∀ᶠ k : ℕ in atTop,
      armijoAcceptsAtExponent
        (nonlinearLeastSquaresObjective r)
        (x k)
        (levenbergMarquardtDirection r (μ k) (x k))
        (leastSquaresGradient r (x k))
        run.β run.σ 1 0 := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  let s : ℕ → Point n := fun k ↦ levenbergMarquardtDirection r (μ k) (x k)
  let Astar : MatrixN n := gaussNewtonNormalMatrix r xStar
  let Sstar : MatrixN n := leastSquaresCorrectionMatrix r xStar
  have hDirectionZero :
      Tendsto (fun k : ℕ ↦ s k) atTop (nhds 0) := by
    simpa [s] using
      levenbergMarquardtDirection_tendsto_zero_atLimit
        (r := r) (x := x) (μ := μ) (xStar := xStar) hResidualC2 hStationary hTendsto hn
        hGram_smallest_pos hMuTendsto
  rcases armijoModelQuadratic_limit_lowerBound
      (r := r) (xStar := xStar) run hn hCorrectionSymm hGram_smallest_pos hRate_lt_one
      hSigma_lt with ⟨c, hc_pos, hModelLower⟩
  let η : ℝ := c / 4
  have hη_pos : 0 < η := by
    dsimp [η]
    linarith
  have hObjectiveC2 :
      ContDiffAt ℝ 2 f xStar :=
    nonlinearLeastSquaresObjective_contDiffAt_of_contDiffAt
      (r := r) (xStar := xStar) hResidualC2
  have hObjectiveC2Nhds :
      ∃ s ∈ nhds xStar, ContDiffOn ℝ 2 f s := by
    simpa using hObjectiveC2.contDiffOn le_rfl (by simp)
  rcases exists_contDiffOn_ball_of_nhds hObjectiveC2Nhds with ⟨δC2, hδC2_pos, hBallC2⟩
  rcases hessianQuadratic_close_on_ball
      (r := r) (xStar := xStar) hResidualC2 hη_pos with ⟨δH, hδH_pos, hHessianClose⟩
  let δ : ℝ := min δC2 δH
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    exact lt_min hδC2_pos hδH_pos
  have hBallC2Small : ContDiffOn ℝ 2 f (Metric.ball xStar δ) := by
    -- Shrink the `C²` ball so the same neighborhood also carries the Hessian defect bound.
    refine hBallC2.mono ?_
    intro z hz
    have hz' : dist z xStar < δ := by
      simpa [Metric.mem_ball, δ] using hz
    have : dist z xStar < δC2 := lt_of_lt_of_le hz' (min_le_left _ _)
    simpa [Metric.mem_ball] using this
  have hQuadraticSmall :
      ∀ ⦃z : Point n⦄, z ∈ Metric.ball xStar δ → ∀ u : Point n,
        |inner ℝ u
            (((hessianAt f z) - (hessianAt f xStar)) u)| ≤
          η * ‖u‖ ^ 2 := by
    intro z hz u
    have hz' : z ∈ Metric.ball xStar δH := by
      have hzDist : dist z xStar < δ := by
        simpa [Metric.mem_ball, δ] using hz
      have : dist z xStar < δH := lt_of_lt_of_le hzDist (min_le_right _ _)
      simpa [Metric.mem_ball] using this
    simpa [f] using hHessianClose hz' u
  have hSegmentInside :
      ∀ᶠ k : ℕ in atTop, segment ℝ (x k) (x k + s k) ⊆ Metric.ball xStar δ := by
    exact eventually_levenbergMarquardtTrialSegment_subset_ball
      (r := r) (x := x) (μ := μ) (xStar := xStar) hδ_pos hTendsto hDirectionZero
  have hResidualC2Eventually :
      ∀ᶠ k : ℕ in atTop, ContDiffAt ℝ 2 r (x k) := by
    exact hTendsto.eventually (hResidualC2.eventually (by simp))
  have hRegularizedClose :
      ∀ᶠ k : ℕ in atTop,
        ‖(gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n)) - Astar‖ ≤ η := by
    have hRegularizedTendsto :
        Tendsto
          (fun k : ℕ ↦ gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))
          atTop
          (nhds Astar) :=
      regularizedNormalMatrix_tendsto_atLimit
        (r := r) (x := x) (μ := μ) (xStar := xStar) hResidualC2 hTendsto hMuTendsto
    have hEventuallyLt :
        ∀ᶠ k : ℕ in atTop,
          ‖(gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n)) - Astar‖ < η := by
      simpa [Astar, Metric.mem_ball, dist_eq_norm] using
        hRegularizedTendsto.eventually (Metric.ball_mem_nhds Astar hη_pos)
    filter_upwards [hEventuallyLt] with k hk
    exact le_of_lt hk
  filter_upwards [hSegmentInside, hResidualC2Eventually, hRegularizedClose] with k hkSegment
      hkC2 hkRegularized
  let y : Point n := s k
  let Areg : MatrixN n := gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n)
  let qA : ℝ := inner ℝ (Matrix.toEuclideanLin Astar y) y
  let qS : ℝ := inner ℝ (Matrix.toEuclideanLin Sstar y) y
  let qP : ℝ := inner ℝ (Matrix.toEuclideanLin (Areg - Astar) y) y
  let I : ℝ :=
    ∫ t in (0 : ℝ)..1,
      (1 - t) * inner ℝ y ((fderiv ℝ (gradient f) (x k + t • y)) y)
  have hGradientEq :
      gradient f (x k) = leastSquaresGradient r (x k) := by
    have hkC1 : ContDiffAt ℝ 1 r (x k) := hkC2.of_le (by norm_num)
    have hkDiff : DifferentiableAt ℝ r (x k) := hkC1.differentiableAt (by norm_num)
    simpa [f] using leastSquaresObjective_gradient_eq (r := r) (x := x k) hkDiff
  have hSegmentOne :
      segment ℝ (x k) (x k + y) ⊆ Metric.ball xStar δ := by
    simpa [y, s, one_smul] using hkSegment
  have hTaylor :=
    lineTaylorFormula_withIntegralHessianRemainder
      (D := Metric.ball xStar δ) f (x k) y 1 Metric.isOpen_ball
      (by simpa [one_smul] using hSegmentOne) hBallC2Small
  have hTaylorEq :
      f (x k + y) = f (x k) + inner ℝ (leastSquaresGradient r (x k)) y + I := by
    -- Route correction: freeze the full-step Taylor expansion at `α = 1` before estimating the
    -- remainder integral on the trial segment.
    simpa [f, y, I, LineSearch.profile_apply, LineSearch.profile_zero, hGradientEq, one_smul]
      using hTaylor
  have hAregPosDef : Areg.PosDef := by
    simpa [Areg, scaledLevenbergMarquardtRegularizedNormalMatrix, gaussNewtonNormalMatrix_eq] using
      run.normalMatrix_posDef k
  have hAregStep :
      Matrix.toEuclideanLin Areg y = -leastSquaresGradient r (x k) := by
    letI := hAregPosDef.isUnit.invertible
    -- Positive definiteness makes the inverse spelling stable enough to cancel the normal matrix
    -- once and recover the exact normal equation `Areg * y = -g_k`.
    calc
      Matrix.toEuclideanLin Areg y
          = Matrix.toEuclideanLin Areg
              (-Matrix.toEuclideanLin (Areg⁻¹) (leastSquaresGradient r (x k))) := by
                rw [show y = -Matrix.toEuclideanLin (Areg⁻¹) (leastSquaresGradient r (x k)) by
                  simpa [y, s, Areg] using
                    levenbergMarquardtDirection_eq_neg_inv_apply_gradient
                      (r := r) (μ := μ k) (x := x k)]
      _ = -Matrix.toEuclideanLin (Areg * Areg⁻¹) (leastSquaresGradient r (x k)) := by
            rw [map_neg, toEuclideanLin_mul_apply]
      _ = -leastSquaresGradient r (x k) := by
            simp [Areg]
  have hAregSplit :
      Matrix.toEuclideanLin Areg y =
        Matrix.toEuclideanLin Astar y + Matrix.toEuclideanLin (Areg - Astar) y := by
    -- Separate the varying normal matrix into the frozen endpoint part plus the perturbation.
    apply WithLp.ofLp_injective
    simp [Areg, Astar, y, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hAregQuadratic :
      inner ℝ (Matrix.toEuclideanLin Areg y) y = qA + qP := by
    calc
      inner ℝ (Matrix.toEuclideanLin Areg y) y
          = inner ℝ
              (Matrix.toEuclideanLin Astar y + Matrix.toEuclideanLin (Areg - Astar) y) y := by
                rw [hAregSplit]
      _ = inner ℝ (Matrix.toEuclideanLin Astar y) y +
            inner ℝ (Matrix.toEuclideanLin (Areg - Astar) y) y := by
              rw [inner_add_left]
      _ = qA + qP := by rfl
  have hGradientQuadratic :
      inner ℝ (leastSquaresGradient r (x k)) y = -(qA + qP) := by
    have hStep' : leastSquaresGradient r (x k) = -Matrix.toEuclideanLin Areg y := by
      simpa using (congrArg Neg.neg hAregStep).symm
    rw [hStep']
    simp [hAregQuadratic]
  have hHessianAction :
      (hessianAt f xStar) y = Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y := by
    simpa using
      congrArg (fun L : Point n →ₗ[ℝ] Point n ↦ L y)
        (leastSquaresHessianMatrix_toLinearMap_eq_hessianAt
          (r := r) (xStar := xStar) hResidualC2).symm
  have hHessianSplit :
      Matrix.toEuclideanLin (leastSquaresHessianMatrix r xStar) y =
        Matrix.toEuclideanLin Astar y + Matrix.toEuclideanLin Sstar y := by
    -- Expand the frozen Hessian into its Gauss-Newton and correction parts once.
    apply WithLp.ofLp_injective
    simp [Astar, Sstar, y, leastSquaresHessianMatrix, leastSquaresCorrectionMatrix,
      gaussNewtonNormalMatrix_eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
  have hHessianQuadratic :
      inner ℝ y ((hessianAt f xStar) y) = qA + qS := by
    rw [hHessianAction, real_inner_comm, hHessianSplit]
    simp [qA, qS, inner_add_left, real_inner_comm]
  have hTraceUpper :
      I ≤ (1 / 2 : ℝ) * (qA + qS) + (η / 2) * ‖y‖ ^ 2 := by
    have hTraceUpperRaw :
        I ≤ (1 / 2 : ℝ) * inner ℝ y ((hessianAt f xStar) y) + (η / 2) * ‖y‖ ^ 2 := by
      simpa [I, f, y] using
        armijoTraceIntegral_upper_on_ball
          (r := r) (xStar := xStar) (δ := δ) (η := η)
          (x0 := x k) (s := y) hBallC2Small hSegmentOne (fun z hz ↦ hQuadraticSmall hz y)
    simpa [hHessianQuadratic] using hTraceUpperRaw
  have hModelScalar :
      c * ‖y‖ ^ 2 ≤ (1 / 2 - run.σ) * qA - (1 / 2 : ℝ) * qS := by
    have hRaw := hModelLower y
    have hModelEq :
        inner ℝ
            (Matrix.toEuclideanLin
              (((1 / 2 - run.σ) • Astar) - ((1 / 2 : ℝ) • Sstar)) y)
            y =
          (1 / 2 - run.σ) * qA - (1 / 2 : ℝ) * qS := by
      simp [qA, qS, inner_sub_left, real_inner_smul_left]
    rw [hModelEq] at hRaw
    exact hRaw
  have hPertAbs :
      |qP| ≤ η * ‖y‖ ^ 2 := by
    have hPertVector :
        ‖Matrix.toEuclideanLin (Areg - Astar) y‖ ≤ η * ‖y‖ := by
      calc
        ‖Matrix.toEuclideanLin (Areg - Astar) y‖ ≤ ‖Areg - Astar‖ * ‖y‖ := by
              exact matrix_toEuclideanLin_le_norm_mul (Areg - Astar) y
        _ ≤ η * ‖y‖ := by
              gcongr
    calc
      |qP| = |inner ℝ (Matrix.toEuclideanLin (Areg - Astar) y) y| := by
              simp [qP, real_inner_comm]
      _ ≤ ‖Matrix.toEuclideanLin (Areg - Astar) y‖ * ‖y‖ := by
            simpa [mul_comm] using
              (abs_real_inner_le_norm (Matrix.toEuclideanLin (Areg - Astar) y) y)
      _ ≤ (η * ‖y‖) * ‖y‖ := by
            gcongr
      _ = η * ‖y‖ ^ 2 := by
            rw [pow_two]
            ring
  have hSigmaNonneg : 0 ≤ run.σ := le_of_lt (run.armijoParameters k).rho_pos
  have hOneMinusSigmaNonneg : 0 ≤ 1 - run.σ := by
    linarith [(run.armijoParameters k).rho_lt_half]
  have hOneMinusSigmaLeOne : 1 - run.σ ≤ 1 := by
    linarith
  have hScaledPertAbs :
      |(1 - run.σ) * qP| ≤ η * ‖y‖ ^ 2 := by
    calc
      |(1 - run.σ) * qP| = |1 - run.σ| * |qP| := by
            rw [abs_mul]
      _ = (1 - run.σ) * |qP| := by
            rw [abs_of_nonneg hOneMinusSigmaNonneg]
      _ ≤ (1 - run.σ) * (η * ‖y‖ ^ 2) := by
            gcongr
      _ ≤ η * ‖y‖ ^ 2 := by
            have hNormNonneg : 0 ≤ η * ‖y‖ ^ 2 := by
              positivity
            nlinarith
  have hPertScaledLower :
      -(η * ‖y‖ ^ 2) ≤ (1 - run.σ) * qP := by
    exact (abs_le.mp hScaledPertAbs).1
  have hMainNonneg :
      0 ≤ (1 - run.σ) * (qA + qP) - I := by
    -- The frozen positive model dominates both the varying normal-matrix perturbation and the
    -- Taylor-integral defect once the common error budget is fixed at `η = c / 4`.
    dsimp [η] at hTraceUpper hPertScaledLower
    nlinarith [hTraceUpper, hModelScalar, hPertScaledLower, hc_pos]
  have hTaylorSub :
      f (x k) - f (x k + y) = -inner ℝ (leastSquaresGradient r (x k)) y - I := by
    linarith [hTaylorEq]
  have hGapNonneg :
      0 ≤ f (x k) - f (x k + y) + run.σ * inner ℝ (leastSquaresGradient r (x k)) y := by
    have hGapRewrite :
        f (x k) - f (x k + y) + run.σ * inner ℝ (leastSquaresGradient r (x k)) y =
          (1 - run.σ) * (qA + qP) - I := by
      rw [hTaylorSub, hGradientQuadratic]
      ring
    rw [hGapRewrite]
    exact hMainNonneg
  rw [armijoAcceptsAtExponent_iff]
  -- After the Taylor and normal-equation rewrites, the exponent-`0` Armijo test is exactly the
  -- nonnegativity of the assembled scalar gap proved above.
  have hAcceptsScalar :
      f (x k) - f (x k + y) ≥ -(run.σ * inner ℝ (leastSquaresGradient r (x k)) y) := by
    linarith
  simpa [f, s, y, pow_zero, one_mul, mul_assoc, mul_left_comm, mul_comm] using hAcceptsScalar

/-- Chapter07 Theorem 7.3.8 (source tag `sun_yuan_otm_ch07_theorem_7_3_8_0360`, part 1): let
`x_k` be an
identity-scaled Levenberg-Marquardt Armijo sequence for the canonical nonlinear least-squares
objective attached to `r`, recorded by the source-facing owner
`IsLevenbergMarquardtArmijoSequence`, which retains the accepted-step update
`x (k + 1) = x k + α k • levenbergMarquardtDirection r (μ k) (x k)`. Assume `r` is `C²` at
`xStar`, the iterate sequence converges to the stationary point `xStar`, the Gauss-Newton normal
matrix at `xStar` has positive smallest Hermitian eigenvalue, and the correction matrix induces
 the local rate ratio `levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1`, the
 Armijo sufficient-decrease coefficient satisfies
 `run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2`, and `μ k → 0`.
 Then the accepted step size is eventually full, i.e. `α_k = 1` for all sufficiently large
 `k`. -/
theorem levenbergMarquardt_stepsize_eventually_eq_one
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    ∃ N : ℕ, ∀ k ≥ N, α k = 1 := by
  have hAcceptsExponentZero :
      ∀ᶠ k : ℕ in atTop,
        armijoAcceptsAtExponent
          (nonlinearLeastSquaresObjective r)
          (x k)
          (levenbergMarquardtDirection r (μ k) (x k))
          (leastSquaresGradient r (x k))
          run.β run.σ 1 0 :=
    eventuallyArmijoAcceptsExponentZero
      (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) (xStar := xStar)
      run hResidualC2 hStationary hTendsto hn hCorrectionSymm hGram_smallest_pos hRate_lt_one
      hSigma_lt hMuTendsto
  have hFullStep :
      ∀ᶠ k : ℕ in atTop, α k = 1 := by
    -- Once exponent `0` is accepted on a tail, least acceptance collapses the stored step to `1`.
    filter_upwards [hAcceptsExponentZero] with k hkAccepts
    exact step_eq_one_of_armijoAcceptsExponentZero
      (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) run k hkAccepts
  -- Convert the eventual full-step tail into the textbook `∃ N, ∀ k ≥ N` form.
  exact Filter.eventually_atTop.1 hFullStep

/-- sun_yuan_otm_ch07_theorem_7_3_8_0360 (2): Chapter07 Theorem 7.3.8: under the same canonical
Armijo and identity-scaled Levenberg-Marquardt update hypotheses as in part (1), with the same
local `C²` and stationary-point assumptions at `xStar`, the asymptotic contraction ratio of the
iterate errors is bounded by the source rate ratio `τ = M / l`, expressed here as the canonical
owner `levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm`. -/
theorem limsup_levenbergMarquardt_errorRatio_le
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    limsup (fun k : ℕ ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖) atTop ≤
      levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm := by
  let beta : ℕ → ℝ := fun k ↦ ‖x (k + 1) - xStar‖ / ‖x k - xStar‖
  let majorant : ℕ → ℝ := fun k ↦
    ‖(gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹‖ *
      (‖leastSquaresCorrectionMatrix r (x k)‖ + μ k +
        ‖leastSquaresGradient r (x k) +
            Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ /
          ‖x k - xStar‖)
  let endpoint : ℝ :=
    ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖ * ‖leastSquaresCorrectionMatrix r xStar‖
  have hFullStep :
      ∃ N : ℕ, ∀ k ≥ N, α k = 1 :=
    levenbergMarquardt_stepsize_eventually_eq_one
      (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) (xStar := xStar)
      run hResidualC2 hStationary hTendsto hn hCorrectionSymm hGram_smallest_pos
      hRate_lt_one hSigma_lt hMuTendsto
  have hGradientRemainder :
      Tendsto
        (fun k : ℕ ↦
          ‖leastSquaresGradient r (x k) +
              Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ /
            ‖x k - xStar‖)
        atTop
        (nhds 0) :=
    leastSquaresGradientRemainder_ratio_tendsto_zero
      (r := r) (x := x) (xStar := xStar) hResidualC2 hStationary hTendsto
  have hInverseTail :
      Tendsto
        (fun k : ℕ ↦ (gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹)
        atTop
        (nhds ((gaussNewtonNormalMatrix r xStar)⁻¹)) :=
    regularizedNormalInverse_tendsto_atLimit
      (r := r) (x := x) (μ := μ) (xStar := xStar) hResidualC2 hTendsto hn
      hGram_smallest_pos hMuTendsto
  have hCorrectionTail :
      Tendsto
        (fun k : ℕ ↦ leastSquaresCorrectionMatrix r (x k))
        atTop
        (nhds (leastSquaresCorrectionMatrix r xStar)) :=
    leastSquaresCorrectionMatrix_tendsto_atLimit
      (r := r) (x := x) (xStar := xStar) hResidualC2 hTendsto
  have hFullStepEventually : ∀ᶠ k : ℕ in atTop, α k = 1 := by
    rcases hFullStep with ⟨N, hN⟩
    exact Filter.eventually_atTop.2 ⟨N, fun k hk ↦ hN k hk⟩
  have hPointwise :
      ∀ᶠ k : ℕ in atTop, beta k ≤ majorant k := by
    filter_upwards [hFullStepEventually] with k hk
    -- On the full-step tail, the exact residual identity turns into the scalar majorant directly.
    simpa [beta, majorant] using
      fullStepErrorRatio_le_inverseCorrectionMajorant
        (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) (xStar := xStar)
        run hResidualC2 hStationary k hk
  have hInverseNorm :
      Tendsto
        (fun k : ℕ ↦ ‖(gaussNewtonNormalMatrix r (x k) + μ k • (1 : MatrixN n))⁻¹‖)
        atTop
        (nhds ‖(gaussNewtonNormalMatrix r xStar)⁻¹‖) := by
    exact (continuous_norm.continuousAt.tendsto.comp hInverseTail)
  have hCorrectionNorm :
      Tendsto
        (fun k : ℕ ↦ ‖leastSquaresCorrectionMatrix r (x k)‖)
        atTop
        (nhds ‖leastSquaresCorrectionMatrix r xStar‖) := by
    exact (continuous_norm.continuousAt.tendsto.comp hCorrectionTail)
  have hMajorantTendsto :
      Tendsto majorant atTop (nhds endpoint) := by
    have hInner :
        Tendsto
          (fun k : ℕ ↦
            ‖leastSquaresCorrectionMatrix r (x k)‖ + μ k +
              ‖leastSquaresGradient r (x k) +
                  Matrix.toEuclideanLin (leastSquaresHessianMatrix r (x k)) (xStar - x k)‖ /
                ‖x k - xStar‖)
          atTop
          (nhds ‖leastSquaresCorrectionMatrix r xStar‖) := by
      simpa [add_assoc] using hCorrectionNorm.add (hMuTendsto.add hGradientRemainder)
    simpa [majorant, endpoint] using hInverseNorm.mul hInner
  have hBetaNonneg : ∀ᶠ k : ℕ in atTop, 0 ≤ beta k := by
    refine Filter.Eventually.of_forall ?_
    intro k
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hCobddBeta : IsCoboundedUnder (· ≤ ·) atTop beta := by
    exact Filter.isCoboundedUnder_le_of_eventually_le atTop hBetaNonneg
  have hBddBeta : IsBoundedUnder (· ≤ ·) atTop beta := by
    have hMajorantBound :
        ∀ᶠ k : ℕ in atTop, majorant k < endpoint + 1 := by
      have hLt : endpoint < endpoint + 1 := by linarith
      exact hMajorantTendsto.eventually (Iio_mem_nhds hLt)
    have hBetaBound :
        ∀ᶠ k : ℕ in atTop, beta k ≤ endpoint + 1 := by
      filter_upwards [hPointwise, hMajorantBound] with k hk hlt
      exact le_trans hk (le_of_lt hlt)
    exact Filter.isBoundedUnder_of_eventually_le hBetaBound
  have hEndpoint :
      endpoint ≤ levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm := by
    let hS : (leastSquaresCorrectionMatrix r xStar).IsHermitian :=
      (isHermitian_iff_isSymm).2 hCorrectionSymm
    simpa [endpoint, levenbergMarquardtLocalRateRatio_eq, hS] using
      inverseCorrection_norm_le_localRateRatio_of_isHermitian
        (r := r) (xStar := xStar) hn hS hGram_smallest_pos
  rw [Filter.limsup_le_iff' (u := beta) (f := atTop) (h₁ := hCobddBeta) (h₂ := hBddBeta)]
  intro y hy
  have hEndpointLt : endpoint < y := lt_of_le_of_lt hEndpoint hy
  have hMajorantLt : ∀ᶠ k : ℕ in atTop, majorant k < y := by
    exact hMajorantTendsto.eventually (Iio_mem_nhds hEndpointLt)
  filter_upwards [hPointwise, hMajorantLt] with k hk hlt
  exact le_of_lt (lt_of_le_of_lt hk hlt)

/-- sun_yuan_otm_ch07_theorem_7_3_8_0360 (3): Chapter07 Theorem 7.3.8: under the same canonical
Armijo and identity-scaled Levenberg-Marquardt update hypotheses as in part (1), if `r` is `C²`
at `xStar` and `xStar` is stationary for the nonlinear least-squares objective, then `xStar` is a
strict local minimizer of that objective. -/
theorem levenbergMarquardt_limit_isStrictLocalMin
    (run : IsLevenbergMarquardtArmijoSequence r x μ α mIndex)
    (hResidualC2 : ContDiffAt ℝ 2 r xStar)
    (hStationary : IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar)
    (hTendsto : Tendsto x atTop (nhds xStar))
    (hn : 0 < n)
    (hCorrectionSymm : (leastSquaresCorrectionMatrix r xStar).IsSymm)
    (hGram_smallest_pos :
      0 <
        (isHermitian_conjTranspose_mul_self (residualJacobianMatrix r xStar)).eigenvalues₀
          ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)
    (hRate_lt_one : levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm < 1)
    (hSigma_lt :
      run.σ < (1 - levenbergMarquardtLocalRateRatio r xStar hn hCorrectionSymm) / 2)
    (hMuTendsto : Tendsto μ atTop (nhds 0)) :
    IsStrictLocalMin (nonlinearLeastSquaresObjective r) xStar := by
  let f := nonlinearLeastSquaresObjective r
  let _ := hTendsto
  let _ := hSigma_lt
  let _ := hMuTendsto
  have hObjectiveC2 : ContDiffAt ℝ 2 f xStar := by
    -- Reuse the pointwise `f(x) = (1 / 2) * ‖r x‖²` formula before invoking the Chapter 1 theorem.
    exact ((contDiffAt_const.mul (hResidualC2.norm_sq (𝕜 := ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ nonlinearLeastSquaresObjective_eq_half_norm_sq r y)
  -- Route correction: the Armijo-tail hypotheses are irrelevant once the Hessian positivity at
  -- `xStar` has been isolated, so finish through the Chapter 1 second-order sufficient condition.
  exact
    isStrictLocalMin_of_isStationaryPoint_of_iteratedFDeriv_pos
      f xStar hObjectiveC2 hStationary
      (leastSquaresIteratedFDerivPosAtLimit
        (r := r) (xStar := xStar) hResidualC2 hn hCorrectionSymm
        hGram_smallest_pos hRate_lt_one)

end

end Chapter07Theorem738
