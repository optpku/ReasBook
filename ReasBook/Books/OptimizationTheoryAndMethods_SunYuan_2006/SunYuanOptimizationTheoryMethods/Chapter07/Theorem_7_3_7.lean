/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Order.Filter.Basic
import Mathlib.Order.Filter.AtTopBot.Tendsto
import Mathlib.Topology.MetricSpace.Infsep
import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Sequences
import SunYuanOptimizationTheoryMethods.Chapter02.InitialSublevelSet
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_7
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_7.Sequence
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_6

noncomputable section

open Filter Matrix
open scoped Topology
open scoped LeastSquares

section

variable {m n : ℕ}

-- This file reuses the Chapter 7 scaled Levenberg-Marquardt owners from `Theorem_7_3_6` and
-- keeps only the remaining source-facing global-convergence assumptions local.

/-- The stationary points of `f` at objective value `c`. -/
def levenbergMarquardtSameValueStationaryPoints
    (f : Point n → ℝ) (c : ℝ) : Set (Point n) :=
  {x | IsStationaryPoint f x ∧ f x = c}

@[simp] theorem mem_levenbergMarquardtSameValueStationaryPoints
    {f : Point n → ℝ} {c : ℝ} {x : Point n} :
    x ∈ levenbergMarquardtSameValueStationaryPoints f c ↔
      IsStationaryPoint f x ∧ f x = c :=
  Iff.rfl

/-- Closed and bounded nonlinear least-squares initial sublevel sets are compact. -/
theorem isCompact_initialSublevelSet_nonlinearLeastSquaresObjective
    (r : Point n → Residual m) (xBar : Point n)
    (hClosed :
      IsClosed (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar))
    (hBounded :
      Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar)) :
    IsCompact (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar) :=
  Metric.isCompact_of_isClosed_isBounded hClosed hBounded

namespace IsChapter7LevenbergMarquardtSequence

variable {m n : ℕ}

/-- Helper for Chapter07 Theorem 7.3.7: composing two Euclidean matrix actions is the same as
acting by the product matrix. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : Point n) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) =
      Matrix.toEuclideanLin (A * B) v := by
  -- Move once to coordinates, where this is ordinary `mulVec` associativity.
  apply WithLp.ofLp_injective
  simp [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]

/-- Helper for Chapter07 Theorem 7.3.7: the identity-scaled Levenberg-Marquardt direction is the
negative inverse regularized normal matrix applied to the canonical least-squares gradient. -/
private theorem levenbergMarquardtDirection_eq_neg_inv_apply_gradient
    (r : Point n → Residual m) (μ : ℝ) (x : Point n) :
    levenbergMarquardtDirection r μ x =
      -Matrix.toEuclideanLin
        ((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹)
        (leastSquaresGradient r x) := by
  -- Route correction: normalize the step once through `g[r](x) = J(x)ᵀ r(x)` so later proofs
  -- interact only with the inverse regularized normal matrix.
  rw [
    levenbergMarquardtDirection_eq,
    scaledLevenbergMarquardtDirection_eq,
    gaussNewtonNormalMatrix_eq
  ]
  congr 1
  rw [← toEuclideanLin_mul_apply]
  simp [leastSquaresGradient, scaledLevenbergMarquardtRegularizedNormalMatrix]

/-- Helper for Chapter07 Theorem 7.3.7: the Chapter 7 least-squares gradient owner is the adjoint
of the residual derivative applied to the residual vector. -/
private theorem leastSquaresGradient_eq_fderivAdjoint_apply
    (r : Point n → Residual m) (x : Point n) :
    leastSquaresGradient r x = (fderiv ℝ r x).adjoint (r x) := by
  let pointBasis := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let residualBasis := (EuclideanSpace.basisFun (Fin m) ℝ).toBasis
  have hJacobianLin :
      Matrix.toEuclideanLin (residualJacobianMatrix r x) = (fderiv ℝ r x).toLinearMap := by
    -- The stored Jacobian matrix is exactly the matrix representation of `fderiv r x`.
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    dsimp [pointBasis, residualBasis, residualJacobianMatrix]
    exact Matrix.toLin_toMatrix pointBasis residualBasis (fderiv ℝ r x).toLinearMap
  calc
    leastSquaresGradient r x =
        Matrix.toEuclideanLin ((residualJacobianMatrix r x)ᵀ) (r x) := by
          rfl
    _ = ((Matrix.toEuclideanLin (residualJacobianMatrix r x)).adjoint) (r x) := by
          simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
            congrArg (fun L : Residual m →ₗ[ℝ] Point n ↦ L (r x))
              (Matrix.toEuclideanLin_conjTranspose_eq_adjoint (A := residualJacobianMatrix r x))
    _ = ((fderiv ℝ r x).toLinearMap.adjoint) (r x) := by
          rw [hJacobianLin]
    _ = ((fderiv ℝ r x).adjoint.toLinearMap) (r x) := by
          rw [ContinuousLinearMap.adjoint_toLinearMap]
    _ = (fderiv ℝ r x).adjoint (r x) := by
          rfl

/-- Helper for Chapter07 Theorem 7.3.7: a `C¹` residual map makes the nonlinear least-squares
objective continuous at the evaluation point. -/
private theorem nonlinearLeastSquaresObjective_continuousAt_of_contDiffAt
    (r : Point n → Residual m) {x : Point n} (hr : ContDiffAt ℝ 1 r x) :
    ContinuousAt (nonlinearLeastSquaresObjective r) x := by
  -- Rewrite the objective as half the squared residual norm and transport continuity through
  -- that stable normal form.
  have hResidualCont : ContinuousAt r x := hr.continuousAt
  have hNormSq :
      ContinuousAt (fun y : Point n ↦ ‖r y‖ ^ (2 : ℕ)) x :=
    hResidualCont.norm.pow 2
  have hObjectiveEq :
      nonlinearLeastSquaresObjective r =
        fun y : Point n ↦ ((1 : ℝ) / 2) * ‖r y‖ ^ (2 : ℕ) := by
    ext y
    rw [nonlinearLeastSquaresObjective_eq_half_norm_sq]
  simpa [hObjectiveEq] using hNormSq.const_mul ((1 / 2 : ℝ))

/-- Helper for Chapter07 Theorem 7.3.7: the least-squares gradient converges along any convergent
subsequence of iterates for a `C¹` residual map. -/
private theorem leastSquaresGradientSubseqTendsto
    (r : Point n → Residual m) (x : ℕ → Point n) (φ : ℕ → ℕ) {xStar : Point n}
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar) :
    Tendsto
      (fun i : ℕ ↦ leastSquaresGradient r (x (φ i)))
      atTop
      (nhds (leastSquaresGradient r xStar)) := by
  have hResidual :
      Tendsto (fun i : ℕ ↦ r (x (φ i))) atTop (nhds (r xStar)) :=
    hr.continuousAt.tendsto.comp hxStar
  have hFDeriv :
      Tendsto (fun i : ℕ ↦ fderiv ℝ r (x (φ i))) atTop (nhds (fderiv ℝ r xStar)) :=
    (hr.continuousAt_fderiv (by norm_num)).tendsto.comp hxStar
  have hAdjoint :
      Tendsto
        (fun i : ℕ ↦ (fderiv ℝ r (x (φ i))).adjoint)
        atTop
        (nhds ((fderiv ℝ r xStar).adjoint)) := by
    -- Move the derivative through the continuous adjoint operator once.
    exact (ContinuousLinearMap.adjoint.continuous.continuousAt.tendsto.comp hFDeriv)
  have hApply :
      Tendsto
        (fun i : ℕ ↦ (fderiv ℝ r (x (φ i))).adjoint (r (x (φ i))))
        atTop
        (nhds ((fderiv ℝ r xStar).adjoint (r xStar))) := by
    -- Evaluate the convergent adjoint operators on the convergent residual vectors.
    exact
      (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
        (hAdjoint.prodMk_nhds hResidual)
  simpa [leastSquaresGradient_eq_fderivAdjoint_apply] using hApply

/-- Helper for Chapter07 Theorem 7.3.7: inversion is continuous along any subsequence of
regularized normal matrices converging to a positive definite limit. -/
private theorem regularizedNormalInverseSubseqTendsto
    (A : ℕ → MatrixN n) {P : MatrixN n}
    (hP : P.PosDef) (hP_lim : Tendsto A atTop (nhds P)) :
    Tendsto (fun i : ℕ ↦ (A i)⁻¹) atTop (nhds P⁻¹) := by
  have hdet_ne : P.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det P).mp hP.isUnit).ne_zero
  have hInvCont : ContinuousAt (fun M : MatrixN n ↦ M⁻¹) P := by
    -- Positive definiteness gives invertibility, so matrix inversion is continuous at `P`.
    refine continuousAt_matrix_inv P ?_
    simpa [Ring.inverse] using (continuousAt_inv₀ (x := P.det) hdet_ne)
  exact hInvCont.tendsto.comp hP_lim

/-- Helper for Chapter07 Theorem 7.3.7: along a subsequence whose regularized normal matrices
converge to `P`, the identity-scaled Levenberg-Marquardt directions converge to `-P⁻¹ g(xStar)`.
-/
private theorem levenbergMarquardtDirectionSubseqTendsto
    (r : Point n → Residual m)
    (x : ℕ → Point n) (μ : ℕ → ℝ) (φ : ℕ → ℕ)
    {xStar : Point n} {P : MatrixN n}
    (hxStar : Tendsto (x ∘ φ) atTop (nhds xStar))
    (hr : ContDiffAt ℝ 1 r xStar)
    (hP : P.PosDef)
    (hP_lim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))
        atTop
        (nhds P)) :
    Tendsto
      (fun i : ℕ ↦ levenbergMarquardtDirection r (μ (φ i)) (x (φ i)))
      atTop
      (nhds (-Matrix.toEuclideanLin P⁻¹ (leastSquaresGradient r xStar))) := by
  have hGrad :
      Tendsto
        (fun i : ℕ ↦ leastSquaresGradient r (x (φ i)))
        atTop
        (nhds (leastSquaresGradient r xStar)) :=
    leastSquaresGradientSubseqTendsto (r := r) (x := x) (φ := φ) hxStar hr
  have hInv :
      Tendsto
        (fun i : ℕ ↦
          (gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))⁻¹)
        atTop
        (nhds P⁻¹) :=
    regularizedNormalInverseSubseqTendsto
      (A := fun i : ℕ ↦ gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))
      hP hP_lim
  have hGradCoord :
      Tendsto
        (fun i : ℕ ↦ (leastSquaresGradient r (x (φ i))).ofLp)
        atTop
        (nhds (leastSquaresGradient r xStar).ofLp) := by
    -- Pass the Euclidean gradient limit through the coordinate chart once.
    change Tendsto
      (WithLp.ofLp ∘ fun i : ℕ ↦ leastSquaresGradient r (x (φ i)))
      atTop
      (nhds (leastSquaresGradient r xStar).ofLp)
    exact
      ((PiLp.continuous_ofLp (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ)).tendsto _).comp hGrad
  have hCoord :
      Tendsto
        (fun i : ℕ ↦
          -((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))⁻¹).mulVec
            ((leastSquaresGradient r (x (φ i))).ofLp))
        atTop
        (nhds (-(P⁻¹).mulVec (leastSquaresGradient r xStar).ofLp)) := by
    -- Compare the varying inverse matrices and gradient vectors at the raw coordinate level.
    exact
      ((Continuous.matrix_mulVec continuous_fst continuous_snd).neg.continuousAt.tendsto).comp
        (hInv.prodMk_nhds hGradCoord)
  have hExplicit :
      Tendsto
        (fun i : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))⁻¹)
            (leastSquaresGradient r (x (φ i))))
        atTop
        (nhds (-Matrix.toEuclideanLin P⁻¹ (leastSquaresGradient r xStar))) := by
    -- Transfer the coordinatewise convergence back to Euclidean-space notation.
    have hToLpContinuousAt :
        ContinuousAt (WithLp.toLp 2 : (Fin n → ℝ) → Point n)
          (-(P⁻¹).mulVec (leastSquaresGradient r xStar).ofLp) :=
      (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin n ↦ ℝ)).continuousAt
    have hToLp :
        Tendsto
          (fun i : ℕ ↦
            WithLp.toLp 2
              (-((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))⁻¹).mulVec
                ((leastSquaresGradient r (x (φ i))).ofLp)))
          atTop
          (nhds
            (WithLp.toLp 2
              (-(P⁻¹).mulVec (leastSquaresGradient r xStar).ofLp))) := by
      exact hToLpContinuousAt.tendsto.comp hCoord
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hToLp
  have hEventualEq :
      (fun i : ℕ ↦ levenbergMarquardtDirection r (μ (φ i)) (x (φ i))) =ᶠ[atTop]
        (fun i : ℕ ↦
          -Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r (x (φ i)) + μ (φ i) • (1 : MatrixN n))⁻¹)
            (leastSquaresGradient r (x (φ i)))) := by
    filter_upwards [Filter.Eventually.of_forall fun i : ℕ ↦
      levenbergMarquardtDirection_eq_neg_inv_apply_gradient
        (r := r) (μ := μ (φ i)) (x := x (φ i))] with i hi
    exact hi
  exact hExplicit.congr' hEventualEq.symm

/-- Helper for Chapter07 Theorem 7.3.7: a positive definite regularized normal matrix makes the
Levenberg-Marquardt direction a nonascending direction for the least-squares gradient. -/
private theorem inner_gradient_levenbergMarquardtDirection_nonpos
    (r : Point n → Residual m) {μ : ℝ} {x : Point n}
    (hPosDef : (gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n)).PosDef) :
    inner ℝ (leastSquaresGradient r x) (levenbergMarquardtDirection r μ x) ≤ 0 := by
  have hDirEq :
      levenbergMarquardtDirection r μ x =
        -Matrix.toEuclideanLin
          ((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹)
          (leastSquaresGradient r x) :=
    levenbergMarquardtDirection_eq_neg_inv_apply_gradient (r := r) (μ := μ) (x := x)
  -- Normalize the direction once to the inverse-matrix action on the gradient vector.
  rw [hDirEq]
  by_cases hgx : leastSquaresGradient r x = 0
  · simp [hgx]
  · have hgx' : (leastSquaresGradient r x).ofLp ≠ 0 := by
      simpa using hgx
    have hquad :
        0 <
          dotProduct
            (leastSquaresGradient r x).ofLp
            (((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹).mulVec
              (leastSquaresGradient r x).ofLp) := by
      simpa using hPosDef.inv.dotProduct_mulVec_pos hgx'
    have hInner :
        inner ℝ (leastSquaresGradient r x)
          (-Matrix.toEuclideanLin
            ((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹)
            (leastSquaresGradient r x)) <
          0 := by
      calc
        inner ℝ (leastSquaresGradient r x)
            (-Matrix.toEuclideanLin
              ((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹)
              (leastSquaresGradient r x)) =
              -dotProduct
                (leastSquaresGradient r x).ofLp
                (((gaussNewtonNormalMatrix r x + μ • (1 : MatrixN n))⁻¹).mulVec
                  (leastSquaresGradient r x).ofLp) := by
                    rw [PiLp.inner_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply]
                    simp [dotProduct, mul_comm]
        _ < 0 := by
              exact neg_neg_of_pos hquad
    exact hInner.le

/-- Helper for Chapter07 Theorem 7.3.7: each accepted Armijo step for the Chapter 7 run does not
increase the nonlinear least-squares objective. -/
private theorem objective_nonincrease_of_armijoRun
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ)
    (run :
      IsScaledLevenbergMarquardtArmijoSequence
        (nonlinearLeastSquaresObjective r)
        (leastSquaresGradient r)
        (residualJacobianMatrix r)
        r
        (fun _ : Point n ↦ (1 : MatrixN n))
        x μ α mIndex) :
    ∀ k : ℕ,
      nonlinearLeastSquaresObjective r (x (k + 1)) ≤
        nonlinearLeastSquaresObjective r (x k) := by
  intro k
  have hAccepts := run.acceptsAtExponent k
  rw [armijoAcceptsAtExponent_iff] at hAccepts
  have hParams := run.armijoParameters k
  have hInnerNonpos :
      inner ℝ (leastSquaresGradient r (x k))
        (levenbergMarquardtDirection r (μ k) (x k)) ≤ 0 := by
    -- Positive definiteness of the regularized normal matrix makes the accepted direction
    -- nonascending for the least-squares gradient.
    simpa using
      inner_gradient_levenbergMarquardtDirection_nonpos
        (r := r) (μ := μ k) (x := x k) (run.normalMatrix_posDef k)
  have hCorrectionNonpos :
      run.σ * (run.β ^ mIndex k) * 1 *
          inner ℝ (leastSquaresGradient r (x k))
            (levenbergMarquardtDirection r (μ k) (x k)) ≤
        0 := by
    have hBetaNonneg : 0 ≤ run.β ^ mIndex k := le_of_lt (pow_pos hParams.beta_pos _)
    have hSigmaNonneg : 0 ≤ run.σ := le_of_lt hParams.rho_pos
    have hProdNonneg : 0 ≤ run.σ * (run.β ^ mIndex k) * 1 := by
      positivity
    exact mul_nonpos_of_nonneg_of_nonpos hProdNonneg hInnerNonpos
  have hUpdate :
      nonlinearLeastSquaresObjective r (x (k + 1)) =
        nonlinearLeastSquaresObjective r
          (x k + ((run.β ^ mIndex k) * 1) • levenbergMarquardtDirection r (μ k) (x k)) := by
    -- The stored update uses `α k = β^(m_k)` and the Armijo owner has `τ = 1`.
    simpa [run.step_length k, one_mul, levenbergMarquardtDirection_eq] using
      congrArg (nonlinearLeastSquaresObjective r) (run.update_eq k)
  have hAccepts' :
      nonlinearLeastSquaresObjective r (x (k + 1)) ≤
        nonlinearLeastSquaresObjective r (x k) +
          run.σ * (run.β ^ mIndex k) * 1 *
            inner ℝ (leastSquaresGradient r (x k))
              (levenbergMarquardtDirection r (μ k) (x k)) := by
    simpa [hUpdate, one_mul, mul_assoc, mul_left_comm, mul_comm, levenbergMarquardtDirection_eq]
      using hAccepts
  linarith

/-- Helper for Chapter07 Theorem 7.3.7: the objective values along the Armijo run form an
antitone sequence. -/
private theorem objective_antitone_of_armijoRun
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ)
    (run :
      IsScaledLevenbergMarquardtArmijoSequence
        (nonlinearLeastSquaresObjective r)
        (leastSquaresGradient r)
        (residualJacobianMatrix r)
        r
        (fun _ : Point n ↦ (1 : MatrixN n))
        x μ α mIndex) :
    Antitone (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k)) :=
  antitone_nat_of_succ_le (objective_nonincrease_of_armijoRun
    (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) run)

/-- Helper for Chapter07 Theorem 7.3.7: if both the iterate subsequence and the damping
subsequence converge, then the corresponding regularized normal matrices converge as well. -/
private theorem residualJacobianMatrix_tendsto_of_subseq
    (r : Point n → Residual m) (hC1 : ContDiff ℝ 1 r)
    {xSub : ℕ → Point n} {xStar : Point n}
    (hxSub : Tendsto xSub atTop (nhds xStar)) :
    Tendsto
      (fun i : ℕ ↦ residualJacobianMatrix r (xSub i))
      atTop
      (nhds (residualJacobianMatrix r xStar)) := by
  have hFDeriv :
      Tendsto
      (fun i : ℕ ↦ fderiv ℝ r (xSub i))
      atTop
      (nhds (fderiv ℝ r xStar)) := by
    have hFDerivContinuousAt : ContinuousAt (fderiv ℝ r) xStar :=
      (show ContDiffAt ℝ 1 r xStar from hC1.contDiffAt).continuousAt_fderiv (by norm_num)
    exact hFDerivContinuousAt.tendsto.comp hxSub
  change Tendsto
      (fun i : ℕ ↦ fun row : Fin m ↦ fun col : Fin n ↦ residualJacobianMatrix r (xSub i) row col)
      atTop
      (nhds (fun row : Fin m ↦ fun col : Fin n ↦ residualJacobianMatrix r xStar row col))
  rw [tendsto_pi_nhds]
  intro row
  rw [tendsto_pi_nhds]
  intro col
  -- Evaluate the derivative on the `col`-th basis vector before reading the `row` coordinate.
  have hApply :
      Tendsto
        (fun i : ℕ ↦
          (fderiv ℝ r (xSub i)) (EuclideanSpace.basisFun (Fin n) ℝ col))
        atTop
        (nhds ((fderiv ℝ r xStar) (EuclideanSpace.basisFun (Fin n) ℝ col))) := by
    exact
      (Continuous.clm_apply continuous_fst continuous_snd).continuousAt.tendsto.comp
        (hFDeriv.prodMk_nhds tendsto_const_nhds)
  have hCoord :
      Tendsto
        (fun i : ℕ ↦
          ((fderiv ℝ r (xSub i)) (EuclideanSpace.basisFun (Fin n) ℝ col)) row)
        atTop
        (nhds (((fderiv ℝ r xStar) (EuclideanSpace.basisFun (Fin n) ℝ col)) row)) := by
    exact
      (PiLp.continuous_apply 2 (fun _ : Fin m ↦ ℝ) row).continuousAt.tendsto.comp hApply
  simpa [residualJacobianMatrix, LinearMap.toMatrix_apply] using hCoord

/-- Helper for Chapter07 Theorem 7.3.7: if both the iterate subsequence and the damping
subsequence converge, then the corresponding regularized normal matrices converge as well. -/
private theorem regularizedNormalMatrix_tendsto_of_pairTendsto
    (r : Point n → Residual m) (hC1 : ContDiff ℝ 1 r)
    {xSub : ℕ → Point n} {μSub : ℕ → ℝ} {xStar : Point n} {μStar : ℝ}
    (hxSub : Tendsto xSub atTop (nhds xStar))
    (hμSub : Tendsto μSub atTop (nhds μStar)) :
    Tendsto
      (fun i : ℕ ↦ gaussNewtonNormalMatrix r (xSub i) + μSub i • (1 : MatrixN n))
      atTop
      (nhds (gaussNewtonNormalMatrix r xStar + μStar • (1 : MatrixN n))) := by
  have hJacobian :
      Tendsto
        (fun i : ℕ ↦ residualJacobianMatrix r (xSub i))
        atTop
        (nhds (residualJacobianMatrix r xStar)) :=
    residualJacobianMatrix_tendsto_of_subseq (r := r) hC1 hxSub
  have hJacobianTranspose :
      Tendsto
        (fun i : ℕ ↦ (residualJacobianMatrix r (xSub i))ᵀ)
        atTop
        (nhds ((residualJacobianMatrix r xStar)ᵀ)) := by
    -- Transpose is continuous on the finite-dimensional matrix space.
    exact (Continuous.matrix_transpose continuous_id).continuousAt.tendsto.comp hJacobian
  have hGram :
      Tendsto
        (fun i : ℕ ↦ gaussNewtonNormalMatrix r (xSub i))
        atTop
        (nhds (gaussNewtonNormalMatrix r xStar)) := by
    -- Rewrite `Jᵀ * J` and use continuity of matrix multiplication.
    have hMul :
        Tendsto
          (fun i : ℕ ↦
            (residualJacobianMatrix r (xSub i))ᵀ * residualJacobianMatrix r (xSub i))
          atTop
          (nhds ((residualJacobianMatrix r xStar)ᵀ * residualJacobianMatrix r xStar)) := by
      exact
        (Continuous.matrix_mul continuous_fst continuous_snd).continuousAt.tendsto.comp
          (hJacobianTranspose.prodMk_nhds hJacobian)
    simpa [gaussNewtonNormalMatrix_eq] using hMul
  have hDamping :
      Tendsto
        (fun i : ℕ ↦ μSub i • (1 : MatrixN n))
        atTop
        (nhds (μStar • (1 : MatrixN n))) := by
    -- The identity-matrix damping term depends continuously on the scalar parameter.
    exact ((continuous_id.smul continuous_const).continuousAt).tendsto.comp hμSub
  exact hGram.add hDamping

/-- Helper for Chapter07 Theorem 7.3.7: every convergent iterate subsequence accumulates at a
stationary point having the common objective limit value, after extracting a convergent damping
subsubsequence inside the compact damping interval. -/
private theorem accumulationPoint_mem_sameValueStationaryPoints
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ)
    (run :
      IsScaledLevenbergMarquardtArmijoSequence
        (nonlinearLeastSquaresObjective r)
        (leastSquaresGradient r)
        (residualJacobianMatrix r)
        r
        (fun _ : Point n ↦ (1 : MatrixN n))
        x μ α mIndex)
    (hC1 : ContDiff ℝ 1 r)
    {K : Set (Point n)} (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    {M' : ℝ} (hMuMem : ∀ k, μ k ∈ Set.Icc 0 M')
    {c : ℝ}
    (hObjLim :
      Tendsto (fun k : ℕ ↦ nonlinearLeastSquaresObjective r (x k)) atTop (nhds c))
    (hGramPosDef : ∀ xStar : Point n, (gaussNewtonNormalMatrix r xStar).PosDef)
    {y : Point n} {φ : ℕ → ℕ}
    (hφ : StrictMono φ)
    (hxφ : Tendsto (x ∘ φ) atTop (nhds y)) :
    y ∈ levenbergMarquardtSameValueStationaryPoints (nonlinearLeastSquaresObjective r) c := by
  let pairSeq : ℕ → Point n × ℝ := fun i ↦ (x (φ i), μ (φ i))
  have hPairCompact : IsCompact (K ×ˢ Set.Icc 0 M') :=
    hKCompact.prod isCompact_Icc
  have hPairMem : ∀ i, pairSeq i ∈ K ×ˢ Set.Icc 0 M' := by
    intro i
    exact ⟨hxK (φ i), hMuMem (φ i)⟩
  rcases hPairCompact.tendsto_subseq hPairMem with
    ⟨p, hp, ψ, hψ, hPairTendsto⟩
  rcases p with ⟨ySub, μBar⟩
  have hxSubToYSub :
      Tendsto (x ∘ φ ∘ ψ) atTop (nhds ySub) := by
    have hfst := continuous_fst.continuousAt.tendsto.comp hPairTendsto
    change Tendsto (fun i : ℕ ↦ x (φ (ψ i))) atTop (nhds ySub) at hfst
    change Tendsto (x ∘ φ ∘ ψ) atTop (nhds ySub)
    exact hfst
  have hμSub :
      Tendsto (μ ∘ φ ∘ ψ) atTop (nhds μBar) := by
    have hsnd := continuous_snd.continuousAt.tendsto.comp hPairTendsto
    change Tendsto (fun i : ℕ ↦ μ (φ (ψ i))) atTop (nhds μBar) at hsnd
    change Tendsto (μ ∘ φ ∘ ψ) atTop (nhds μBar)
    exact hsnd
  have hxSubToY :
      Tendsto (x ∘ φ ∘ ψ) atTop (nhds y) :=
    hxφ.comp hψ.tendsto_atTop
  have hySubEq : ySub = y :=
    tendsto_nhds_unique hxSubToYSub hxSubToY
  have hDifferentiableIterate : ∀ k : ℕ, DifferentiableAt ℝ r (x k) := by
    intro k
    exact (show ContDiffAt ℝ 1 r (x k) from hC1.contDiffAt).differentiableAt (by norm_num)
  have hμBar_nonneg : 0 ≤ μBar := hp.2.1
  have hIdentityPosSemidef : (μBar • (1 : MatrixN n)).PosSemidef := by
    simpa [hySubEq] using (Matrix.PosSemidef.one : (1 : MatrixN n).PosSemidef).smul hμBar_nonneg
  have hRegularizedPosDef :
      (gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n)).PosDef := by
    rw [← hySubEq]
    exact (hGramPosDef ySub).add_posSemidef hIdentityPosSemidef
  have hRegularizedLim :
      Tendsto
        (fun i : ℕ ↦
          gaussNewtonNormalMatrix r ((x ∘ φ ∘ ψ) i) +
            (μ ∘ φ ∘ ψ) i • (1 : MatrixN n))
        atTop
        (nhds (gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n))) := by
    simpa [Function.comp, hySubEq] using
      regularizedNormalMatrix_tendsto_of_pairTendsto
        (r := r) hC1 hxSubToYSub hμSub
  have hStationary :
      IsStationaryPoint (nonlinearLeastSquaresObjective r) y := by
    -- Apply the Chapter 7 stationary-point theorem to the convergent pair subsubsequence.
    simpa [Function.comp, hySubEq] using
      ScaledLevenbergMarquardtArmijo.stationary
        r
        (fun _ : Point n ↦ (1 : MatrixN n))
        x μ α mIndex run
        (hφ.comp hψ)
        hxSubToYSub
        (show ContDiffAt ℝ 1 r ySub from hC1.contDiffAt)
        hDifferentiableIterate
        hRegularizedPosDef
        hRegularizedLim
  have hObjectiveAtY :
      Tendsto
        (fun i : ℕ ↦ nonlinearLeastSquaresObjective r ((x ∘ φ ∘ ψ) i))
        atTop
        (nhds (nonlinearLeastSquaresObjective r y)) := by
    -- Transport the subsequence limit through continuity of the least-squares objective.
    exact
      (nonlinearLeastSquaresObjective_continuousAt_of_contDiffAt
          (r := r) (show ContDiffAt ℝ 1 r y from hC1.contDiffAt)).tendsto.comp hxSubToY
  have hObjectiveSubseq :
      Tendsto
        (fun i : ℕ ↦ nonlinearLeastSquaresObjective r ((x ∘ φ ∘ ψ) i))
        atTop
        (nhds c) :=
    hObjLim.comp (hφ.comp hψ).tendsto_atTop
  have hObjectiveEq :
      nonlinearLeastSquaresObjective r y = c :=
    tendsto_nhds_unique hObjectiveAtY hObjectiveSubseq
  exact ⟨hStationary, hObjectiveEq⟩

/-- Helper for Chapter07 Theorem 7.3.7: if every cluster point of a sequence in a compact set lies
in `S`, then the sequence eventually stays in every neighborhood of `S`. -/
private theorem eventually_close_to_set_of_cluster_subset
    {K S : Set (Point n)} {x : ℕ → Point n}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hCluster :
      ∀ {y : Point n} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε := by
  classical
  let nearS : Set (Point n) := {z | ∃ y ∈ S, dist z y < ε}
  have hNearSOpen : IsOpen nearS := by
    -- Any point already close to `S` stays close inside a witness-centered open ball.
    rw [isOpen_iff_mem_nhds]
    intro z hz
    rcases hz with ⟨y, hyS, hyz⟩
    refine Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hyz) ?_
    intro w hw
    exact ⟨y, hyS, hw⟩
  by_contra hEventuallyNear
  have hFrequentlyFar :
      ∃ᶠ k in atTop, ¬ ∃ y ∈ S, dist (x k) y < ε := by
    exact Filter.not_eventually.1 hEventuallyNear
  have hFrequentlyBad :
      ∃ᶠ k in atTop, x k ∈ K ∩ nearSᶜ := by
    refine (hFrequentlyFar.and_eventually (Filter.Eventually.of_forall hxK)).mono ?_
    intro k hk
    exact ⟨hk.2, hk.1⟩
  have hBadClosed : IsClosed (K ∩ nearSᶜ) :=
    hKCompact.isClosed.inter hNearSOpen.isClosed_compl
  have hBadCompact : IsCompact (K ∩ nearSᶜ) :=
    hKCompact.of_isClosed_subset hBadClosed Set.inter_subset_left
  rcases hBadCompact.tendsto_subseq' hFrequentlyBad with
    ⟨y, hyBad, φ, hφ, hφTendsto⟩
  have hyS : y ∈ S := hCluster hφ hφTendsto
  have hyNearS : y ∈ nearS := by
    exact ⟨y, hyS, by simpa using hε⟩
  exact hyBad.2 hyNearS

/-- Helper for Chapter07 Theorem 7.3.7: if the cluster set of `x` is a finite subset `S` and the
successive differences vanish, then the whole sequence converges to a point of `S`. -/
private theorem finiteCluster_tendsto_of_steps_tendsto_zero
    {K S : Set (Point n)} {x : ℕ → Point n}
    (hKCompact : IsCompact K)
    (hxK : ∀ k, x k ∈ K)
    (hSFinite : S.Finite)
    (hCluster :
      ∀ {y : Point n} {φ : ℕ → ℕ},
        StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) → y ∈ S)
    (hStep :
      Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0)) :
    ∃ y ∈ S, Tendsto x atTop (nhds y) := by
  classical
  rcases hKCompact.tendsto_subseq hxK with ⟨xBar, hxBarK, φ, hφ, hφTendsto⟩
  have hxBarS : xBar ∈ S := hCluster hφ hφTendsto
  by_cases hSub : S.Subsingleton
  · refine ⟨xBar, hxBarS, ?_⟩
    refine Metric.tendsto_atTop.2 ?_
    intro ε hε
    -- In the singleton case, eventual proximity to `S` is exactly convergence to `xBar`.
    rcases (eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster) hε).exists_forall_of_atTop with
      ⟨N, hN⟩
    refine ⟨N, ?_⟩
    intro k hk
    rcases hN k hk with ⟨y, hyS, hyDist⟩
    have hyEq : y = xBar := hSub hyS hxBarS
    simpa [hyEq] using hyDist
  · have hSNontrivial : S.Nontrivial := Set.not_subsingleton_iff.1 hSub
    have hInfsepPos : 0 < S.infsep :=
      (hSFinite.infsep_pos_iff_nontrivial).2 hSNontrivial
    let ε₀ : ℝ := S.infsep / 3
    have hε₀ : 0 < ε₀ := by
      dsimp [ε₀]
      linarith
    have hNear₀ :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < ε₀ :=
      eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster) hε₀
    rcases hNear₀.exists_forall_of_atTop with ⟨Nnear, hNear₀N⟩
    have hStepDist :
        Tendsto (fun k ↦ dist (x (k + 1)) (x k)) atTop (nhds 0) := by
      simpa [dist_eq_norm] using hStep.norm
    have hStepSmall :
        ∀ᶠ k in atTop, dist (x (k + 1)) (x k) < ε₀ := by
      exact hStepDist.eventually (Iio_mem_nhds hε₀)
    rcases hStepSmall.exists_forall_of_atTop with ⟨Nstep, hStepSmallN⟩
    let N₀ : ℕ := max Nnear Nstep
    let center : ℕ → Point n := fun k ↦
      if hk : Nnear ≤ k then Classical.choose (hNear₀N k hk) else xBar
    have hCenter_mem : ∀ k, Nnear ≤ k → center k ∈ S := by
      intro k hk
      dsimp [center]
      simp [hk, (Classical.choose_spec (hNear₀N k hk)).1]
    have hCenter_dist : ∀ k, Nnear ≤ k → dist (x k) (center k) < ε₀ := by
      intro k hk
      dsimp [center]
      simpa [hk] using (Classical.choose_spec (hNear₀N k hk)).2
    have hCenter_eq_succ : ∀ k, N₀ ≤ k → center (k + 1) = center k := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans (Nat.le_max_left _ _) hk
      have hkNearSucc : Nnear ≤ k + 1 := le_trans hkNear (Nat.le_succ _)
      have hkStep : dist (x (k + 1)) (x k) < ε₀ :=
        hStepSmallN k (le_trans (Nat.le_max_right _ _) hk)
      by_contra hNe
      have hInfsepLe :
          S.infsep ≤ dist (center k) (center (k + 1)) :=
        Set.infsep_le_dist_of_mem
          (hCenter_mem k hkNear)
          (hCenter_mem (k + 1) hkNearSucc)
          (by exact fun hEq ↦ hNe hEq.symm)
      have hTailLe :
          dist (center k) (center (k + 1)) ≤
            dist (center k) (x k) +
              dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
        calc
          dist (center k) (center (k + 1)) ≤
              dist (center k) (x k) + dist (x k) (center (k + 1)) := by
                exact dist_triangle _ _ _
          _ ≤ dist (center k) (x k) +
                (dist (x k) (x (k + 1)) + dist (x (k + 1)) (center (k + 1))) := by
                gcongr
                exact dist_triangle _ _ _
          _ = dist (center k) (x k) +
                dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) := by
                ring
      have hDistCenter : dist (center k) (x k) < ε₀ := by
        simpa [dist_comm] using hCenter_dist k hkNear
      have hDistCenterSucc : dist (x (k + 1)) (center (k + 1)) < ε₀ :=
        hCenter_dist (k + 1) hkNearSucc
      have hStrict :
          dist (center k) (center (k + 1)) < 3 * ε₀ := by
        have hkStep' : dist (x k) (x (k + 1)) < ε₀ := by
          simpa [dist_comm] using hkStep
        have hAll1 :
            dist (center k) (x k) + dist (x k) (x (k + 1)) < ε₀ + ε₀ := by
          exact add_lt_add hDistCenter hkStep'
        have hAll :
            dist (center k) (x k) + dist (x k) (x (k + 1)) +
                dist (x (k + 1)) (center (k + 1)) <
              3 * ε₀ := by
          have hTmp :
              dist (center k) (x k) + dist (x k) (x (k + 1)) +
                  dist (x (k + 1)) (center (k + 1)) <
                (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) :=
            add_lt_add_left hAll1 _
          have hRight :
              (ε₀ + ε₀) + dist (x (k + 1)) (center (k + 1)) < 3 * ε₀ := by
            nlinarith [hDistCenterSucc]
          exact lt_trans hTmp hRight
        exact lt_of_le_of_lt hTailLe hAll
      have hThree : 3 * ε₀ = S.infsep := by
        dsimp [ε₀]
        ring
      have hThreeLe : 3 * ε₀ ≤ dist (center k) (center (k + 1)) := by
        rw [hThree]
        exact hInfsepLe
      exact False.elim (not_lt_of_ge hThreeLe hStrict)
    have hCenter_const :
        ∀ m : ℕ, center (N₀ + m) = center N₀ := by
      intro m
      induction m with
      | zero =>
          simp
      | succ m hm =>
          have hEq : center (N₀ + m + 1) = center (N₀ + m) := by
            simpa [Nat.add_assoc] using
              hCenter_eq_succ (N₀ + m) (Nat.le_add_right _ _)
          simpa [Nat.add_assoc, hm] using hEq
    let xLim : Point n := center N₀
    have hNnear : Nnear ≤ N₀ := Nat.le_max_left _ _
    have hxLimS : xLim ∈ S := by
      dsimp [xLim]
      exact hCenter_mem N₀ hNnear
    have hCenter_tail :
        ∀ k, N₀ ≤ k → dist (x k) xLim < ε₀ := by
      intro k hk
      have hkNear : Nnear ≤ k := le_trans hNnear hk
      have hkEq : center k = xLim := by
        have hk' : k = N₀ + (k - N₀) := by
          exact (Nat.add_sub_of_le hk).symm
        rw [hk', hCenter_const]
      simpa [xLim, hkEq] using hCenter_dist k hkNear
    have hUnique_center :
        ∀ {k : ℕ} {y : Point n}, N₀ ≤ k → y ∈ S → dist (x k) y < ε₀ → y = xLim := by
      intro k y hk hyS hyDist
      by_contra hNe
      have hInfsepLe : S.infsep ≤ dist y xLim :=
        Set.infsep_le_dist_of_mem hyS hxLimS hNe
      have hDistTail : dist (x k) xLim < ε₀ := hCenter_tail k hk
      have hTriangle : dist y xLim ≤ dist y (x k) + dist (x k) xLim :=
        dist_triangle _ _ _
      have hStrict : dist y xLim < 2 * ε₀ := by
        have hyDist' : dist y (x k) < ε₀ := by
          simpa [dist_comm] using hyDist
        have hSum : dist y (x k) + dist (x k) xLim < ε₀ + ε₀ := by
          nlinarith [hyDist', hDistTail]
        exact lt_of_le_of_lt hTriangle (by simpa [two_mul] using hSum)
      have hTwo : 2 * ε₀ < S.infsep := by
        dsimp [ε₀]
        nlinarith [hInfsepPos]
      have hTwoLt : 2 * ε₀ < dist y xLim := lt_of_lt_of_le hTwo hInfsepLe
      exact False.elim (not_lt_of_ge hTwoLt.le hStrict)
    refine ⟨xLim, hxLimS, Metric.tendsto_atTop.2 ?_⟩
    intro ε hε
    have hNearε :
        ∀ᶠ k in atTop, ∃ y ∈ S, dist (x k) y < min ε ε₀ :=
      eventually_close_to_set_of_cluster_subset
        (hKCompact := hKCompact) (hxK := hxK) (hCluster := hCluster)
        (lt_min hε hε₀)
    -- Once the auxiliary centers stabilize, every nearby point of `S` must equal `xLim`.
    rcases hNearε.exists_forall_of_atTop with ⟨Nε, hNε⟩
    refine ⟨max N₀ Nε, ?_⟩
    intro k hk
    have hkTail : N₀ ≤ k := le_trans (Nat.le_max_left _ _) hk
    have hkNear : Nε ≤ k := le_trans (Nat.le_max_right _ _) hk
    rcases hNε k hkNear with ⟨y, hyS, hyDist⟩
    have hyEq : y = xLim :=
      hUnique_center hkTail hyS (lt_of_lt_of_le hyDist (min_le_right _ _))
    simpa [hyEq] using lt_of_lt_of_le hyDist (min_le_left _ _)

/-- Chapter07 Theorem 7.3.7: let `x_k` be generated by the
Chapter 7 Levenberg-Marquardt method for the nonlinear least-squares objective attached to `r`,
recorded here by the canonical Armijo Levenberg-Marquardt run owner from Theorem 7.3.6,
specialized to the identity scaling matrix `D(x) = 1`. This keeps the accepted-step/sufficient-
decrease semantics used when the source proof invokes Theorem 7.3.6. The same source proof also
passes to the limit `g(x_(k_i)) → g(xStar) = 0`, so the residual map is recorded here as
continuously differentiable.
Assume every level set
`L(x̄) = {x | f x ≤ f x̄}` of `f` is closed and bounded, for every objective value `c` the
stationary set `{x | IsStationaryPoint f x ∧ f x = c}` is finite, every Gram matrix
`J(x)ᵀ * J(x)` built from the Jacobian of `r` is positive definite, and the damping sequence
`μ_k` is bounded above. Then the whole iterate sequence converges to a stationary point of `f`.
-/
theorem tendsto_stationaryPoint_of_finite_sameValueStationaryPoints
    {m n : ℕ}
    (r : Point n → Residual m) (x : ℕ → Point n) (μ α : ℕ → ℝ) (mIndex : ℕ → ℕ)
    (run :
      IsScaledLevenbergMarquardtArmijoSequence
        (nonlinearLeastSquaresObjective r)
        (leastSquaresGradient r)
        (residualJacobianMatrix r)
        r
        (fun _ : Point n ↦ (1 : Matrix (Fin n) (Fin n) ℝ))
        x μ α mIndex)
    (hC1 : ContDiff ℝ 1 r)
    (hLevelClosed :
      ∀ xBar : Point n,
        IsClosed (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar))
    (hLevelBounded :
      ∀ xBar : Point n,
        Bornology.IsBounded (initialSublevelSet (nonlinearLeastSquaresObjective r) xBar))
    (hSameValueFinite :
      ∀ c : ℝ,
        Set.Finite
          (levenbergMarquardtSameValueStationaryPoints (nonlinearLeastSquaresObjective r) c))
    (hGramPosDef :
      ∀ xStar : Point n, (gaussNewtonNormalMatrix r xStar).PosDef)
    (hMuBoundedAbove : ∃ M : ℝ, ∀ k : ℕ, μ k ≤ M) :
    ∃ xStar : Point n,
      Tendsto x atTop (nhds xStar) ∧
        IsStationaryPoint (nonlinearLeastSquaresObjective r) xStar := by
  let f : Point n → ℝ := nonlinearLeastSquaresObjective r
  let K : Set (Point n) := initialSublevelSet f (x 0)
  have hObjectiveAntitone : Antitone (fun k : ℕ ↦ f (x k)) :=
    objective_antitone_of_armijoRun (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) run
  have hxK : ∀ k, x k ∈ K := by
    intro k
    change f (x k) ≤ f (x 0)
    exact hObjectiveAntitone (Nat.zero_le k)
  have hKCompact : IsCompact K := by
    -- Closed and bounded initial sublevel sets contain every iterate and form the compact trap.
    simpa [f, K] using
      isCompact_initialSublevelSet_nonlinearLeastSquaresObjective
        r (x 0) (hLevelClosed (x 0)) (hLevelBounded (x 0))
  have hObjectiveNonneg : ∀ k : ℕ, 0 ≤ f (x k) := by
    intro k
    dsimp [f]
    rw [nonlinearLeastSquaresObjective_eq_half_norm_sq]
    positivity
  have hNotAtBot : ¬ Tendsto (fun k : ℕ ↦ f (x k)) atTop atBot := by
    intro hBot
    have hEventuallyNeg : ∀ᶠ k : ℕ in atTop, f (x k) < 0 :=
      hBot.eventually (Iio_mem_atBot (0 : ℝ))
    have hEventuallyNonneg : ∀ᶠ k : ℕ in atTop, ¬ f (x k) < 0 :=
      Filter.Eventually.of_forall fun k ↦ not_lt.mpr (hObjectiveNonneg k)
    rcases hEventuallyNeg.exists_forall_of_atTop with ⟨Nneg, hNneg⟩
    rcases hEventuallyNonneg.exists_forall_of_atTop with ⟨Nnonneg, hNnonneg⟩
    exact
      hNnonneg
        (max Nneg Nnonneg)
        (le_max_right _ _)
        (hNneg (max Nneg Nnonneg) (le_max_left _ _))
  rcases tendsto_atTop_of_antitone hObjectiveAntitone with hBot | ⟨c, hObjLim⟩
  · exact False.elim (hNotAtBot hBot)
  · rcases hMuBoundedAbove with ⟨M, hMuLe⟩
    let M' : ℝ := max M 0
    have hMuMem : ∀ k : ℕ, μ k ∈ Set.Icc 0 M' := by
      intro k
      refine ⟨le_of_lt (run.mu_pos k), ?_⟩
      exact le_trans (hMuLe k) (le_max_left _ _)
    have hCluster :
        ∀ {y : Point n} {φ : ℕ → ℕ},
          StrictMono φ → Tendsto (x ∘ φ) atTop (nhds y) →
            y ∈ levenbergMarquardtSameValueStationaryPoints f c := by
      intro y φ hφ hxφ
      simpa [f] using
        accumulationPoint_mem_sameValueStationaryPoints
          (r := r) (x := x) (μ := μ) (α := α) (mIndex := mIndex) run hC1
          (hKCompact := hKCompact) (hxK := hxK)
          (hMuMem := hMuMem) (hObjLim := by simpa [f] using hObjLim)
          hGramPosDef hφ hxφ
    have hStepTendsto :
        Tendsto (fun k ↦ x (k + 1) - x k) atTop (nhds 0) := by
      by_contra hNotStep
      have hNotNorm :
          ¬ Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (nhds (0 : ℝ)) := by
        intro hNorm
        apply hNotStep
        simpa [tendsto_iff_dist_tendsto_zero, dist_eq_norm] using hNorm
      have hNormChar :
          Tendsto (fun k : ℕ ↦ ‖x (k + 1) - x k‖) atTop (nhds (0 : ℝ)) ↔
            ∀ ε > 0, ∃ N, ∀ n ≥ N, dist (‖x (n + 1) - x n‖) 0 < ε := by
        exact Metric.tendsto_atTop
      rw [hNormChar] at hNotNorm
      push Not at hNotNorm
      rcases hNotNorm with ⟨ε, hε, hεfail⟩
      have hBadFreq : ∃ᶠ k : ℕ in atTop, ε ≤ ‖x (k + 1) - x k‖ := by
        rw [frequently_atTop]
        intro N
        rcases hεfail N with ⟨n, hnN, hn⟩
        refine ⟨n, hnN, ?_⟩
        simpa [Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hn
      rcases extraction_of_frequently_atTop hBadFreq with ⟨φ, hφ, hφBad⟩
      let pairSeq : ℕ → Point n × ℝ := fun i ↦ (x (φ i), μ (φ i))
      have hPairCompact : IsCompact (K ×ˢ Set.Icc 0 M') :=
        hKCompact.prod isCompact_Icc
      have hPairMem : ∀ i, pairSeq i ∈ K ×ˢ Set.Icc 0 M' := by
        intro i
        exact ⟨hxK (φ i), hMuMem (φ i)⟩
      rcases hPairCompact.tendsto_subseq hPairMem with
        ⟨p, hp, ψ, hψ, hPairTendsto⟩
      rcases p with ⟨y, μBar⟩
      have hxSub :
          Tendsto (x ∘ φ ∘ ψ) atTop (nhds y) := by
        have hfst := continuous_fst.continuousAt.tendsto.comp hPairTendsto
        change Tendsto (fun i : ℕ ↦ x (φ (ψ i))) atTop (nhds y) at hfst
        change Tendsto (x ∘ φ ∘ ψ) atTop (nhds y)
        exact hfst
      have hμSub :
          Tendsto (μ ∘ φ ∘ ψ) atTop (nhds μBar) := by
        have hsnd := continuous_snd.continuousAt.tendsto.comp hPairTendsto
        change Tendsto (fun i : ℕ ↦ μ (φ (ψ i))) atTop (nhds μBar) at hsnd
        change Tendsto (μ ∘ φ ∘ ψ) atTop (nhds μBar)
        exact hsnd
      have hyStationary :
          IsStationaryPoint f y := by
        exact (hCluster (hφ.comp hψ) hxSub).1
      have hDifferentiableIterate : ∀ k : ℕ, DifferentiableAt ℝ r (x k) := by
        intro k
        exact (show ContDiffAt ℝ 1 r (x k) from hC1.contDiffAt).differentiableAt (by norm_num)
      have hμBar_nonneg : 0 ≤ μBar := hp.2.1
      have hIdentityPosSemidef : (μBar • (1 : MatrixN n)).PosSemidef := by
        simpa using (Matrix.PosSemidef.one : (1 : MatrixN n).PosSemidef).smul hμBar_nonneg
      have hRegularizedPosDef :
          (gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n)).PosDef :=
        (hGramPosDef y).add_posSemidef hIdentityPosSemidef
      have hRegularizedLim :
          Tendsto
            (fun i : ℕ ↦
              gaussNewtonNormalMatrix r ((x ∘ φ ∘ ψ) i) +
                (μ ∘ φ ∘ ψ) i • (1 : MatrixN n))
            atTop
            (nhds (gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n))) := by
        simpa [Function.comp] using
          regularizedNormalMatrix_tendsto_of_pairTendsto
            (r := r) hC1 hxSub hμSub
      have hDirectionRaw :
          Tendsto
            (fun i : ℕ ↦
              levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i))
            atTop
            (nhds
              (-Matrix.toEuclideanLin
                (gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n))⁻¹
                (leastSquaresGradient r y))) := by
        -- Route correction: use the now-stable regularized-matrix limit bridge instead of
        -- unfolding the Jacobian-to-Gram transport inside the contradiction.
        simpa [Function.comp] using
          levenbergMarquardtDirectionSubseqTendsto
            (r := r) (x := x) (μ := μ) (φ := φ ∘ ψ)
            (xStar := y)
            (P := gaussNewtonNormalMatrix r y + μBar • (1 : MatrixN n))
            hxSub
            (show ContDiffAt ℝ 1 r y from hC1.contDiffAt)
            hRegularizedPosDef
            hRegularizedLim
      have hDirection :
          Tendsto
            (fun i : ℕ ↦
              levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i))
            atTop
            (nhds 0) := by
        have hGradientZero : leastSquaresGradient r y = 0 := by
          rw [← leastSquaresObjective_gradient_eq
              (r := r) (x := y) ((show ContDiffAt ℝ 1 r y from hC1.contDiffAt).differentiableAt
                (by norm_num))]
          simpa [f] using hyStationary.gradient_eq_zero
        simpa [hGradientZero] using hDirectionRaw
      have hAlphaBounds : ∀ i : ℕ, 0 ≤ α ((φ ∘ ψ) i) ∧ α ((φ ∘ ψ) i) ≤ 1 := by
        intro i
        have hParams := run.armijoParameters ((φ ∘ ψ) i)
        constructor
        · rw [run.step_length ((φ ∘ ψ) i)]
          exact pow_nonneg (le_of_lt hParams.beta_pos) _
        · rw [run.step_length ((φ ∘ ψ) i)]
          exact pow_le_one₀ (le_of_lt hParams.beta_pos) hParams.beta_lt_one.le
      have hScaledDirection :
          Tendsto
            (fun i : ℕ ↦
              α ((φ ∘ ψ) i) •
                levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i))
            atTop
            (nhds 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        refine squeeze_zero'
          (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
          (Filter.Eventually.of_forall fun i ↦ ?_)
          (by simpa using hDirection.norm)
        rcases hAlphaBounds i with ⟨hα0, hα1⟩
        have hαAbsLe : |α ((φ ∘ ψ) i)| ≤ 1 := by
          rwa [abs_of_nonneg hα0]
        calc
          ‖α ((φ ∘ ψ) i) •
              levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i)‖ =
              ‖α ((φ ∘ ψ) i)‖ *
                ‖levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i)‖ := by
                  rw [norm_smul]
          _ ≤ 1 *
                ‖levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i)‖ := by
                  gcongr
                  simpa using hαAbsLe
          _ = ‖levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i)‖ := by
                ring
      have hStepSubseq :
          Tendsto
            (fun i : ℕ ↦ x ((φ ∘ ψ) i + 1) - x ((φ ∘ ψ) i))
            atTop
            (nhds 0) := by
        have hStepEq :
            ∀ i : ℕ,
              x ((φ ∘ ψ) i + 1) - x ((φ ∘ ψ) i) =
                α ((φ ∘ ψ) i) •
                  levenbergMarquardtDirection r ((μ ∘ φ ∘ ψ) i) ((x ∘ φ ∘ ψ) i) := by
          intro i
          rw [run.update_eq ((φ ∘ ψ) i)]
          simp [Function.comp, levenbergMarquardtDirection_eq]
        exact hScaledDirection.congr' (Filter.Eventually.of_forall fun i ↦ (hStepEq i).symm)
      have hEventuallySmall :
          ∀ᶠ i : ℕ in atTop, ‖x ((φ ∘ ψ) i + 1) - x ((φ ∘ ψ) i)‖ < ε := by
        simpa [dist_eq_norm] using hStepSubseq.norm.eventually (Iio_mem_nhds (by simpa using hε))
      have hEventuallyLarge :
          ∀ᶠ i : ℕ in atTop, ε ≤ ‖x ((φ ∘ ψ) i + 1) - x ((φ ∘ ψ) i)‖ :=
        Filter.Eventually.of_forall fun i ↦ by simpa [Function.comp] using hφBad (ψ i)
      rcases hEventuallySmall.exists_forall_of_atTop with ⟨Nsmall, hNsmall⟩
      rcases hEventuallyLarge.exists_forall_of_atTop with ⟨Nlarge, hNlarge⟩
      exact (not_lt_of_ge
        (hNlarge (max Nsmall Nlarge) (le_max_right _ _))
        (hNsmall (max Nsmall Nlarge) (le_max_left _ _))).elim
    rcases finiteCluster_tendsto_of_steps_tendsto_zero
        (hKCompact := hKCompact)
        (hxK := hxK)
        (hSFinite := hSameValueFinite c)
        (hCluster := hCluster)
        (hStep := hStepTendsto) with
      ⟨xStar, hxStarS, hxTendsto⟩
    exact ⟨xStar, hxTendsto, hxStarS.1⟩

end IsChapter7LevenbergMarquardtSequence

end
