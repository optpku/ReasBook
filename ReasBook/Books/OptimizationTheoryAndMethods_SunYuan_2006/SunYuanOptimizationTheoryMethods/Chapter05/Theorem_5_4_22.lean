/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.BFGSMethod
import SunYuanOptimizationTheoryMethods.Chapter05.Exercise_5_3
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_19
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_13.Transport
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_22.Run
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_5
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_21.Bridge
noncomputable section

open Filter
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder

section Chapter05Theorem5422

variable {n : ℕ}

-- Local declaration justification (source-local notation): this item is fixed to the source
-- ambient space `ℝ^n`, and the short alias keeps the textbook formulas local to this theorem
-- instead of creating a reusable notation surface.
local notation "Point" => EuclideanSpace ℝ (Fin n)
-- Local declaration justification (source-local notation): the transport lemmas between matrices
-- and continuous linear maps are used only inside this theorem-local proof file.
local notation "Operator" => Point →L[ℝ] Point
-- Local declaration justification (source-local notation): the theorem uses only the square
-- real matrix type attached to the same fixed ambient dimension, so the short alias remains
-- item-local rather than a project-wide notation.
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-- The reference inverse Hessian `∇²f(x*)⁻¹` used in the local BFGS start condition. -/
def bfgsReferenceInverse
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : MatrixN :=
  (quasiNewtonHessianMatrix f h.xStar)⁻¹

/-- The weighted Frobenius-type BFGS matrix norm `‖E‖_W = √(trace (W * E * W * Eᵀ))`
used for the initial inverse-Hessian error in the local BFGS theorem. -/
def bfgsMatrixNorm (W E : MatrixN) : ℝ :=
  Real.sqrt (Matrix.trace (W * E * W * E.transpose))

/-- The local error size `σ(x, xNext) = max {‖x - x*‖, ‖xNext - x*‖}` from `(5.4.133)`. -/
def bfgsSigma (x xNext xStar : Point) : ℝ :=
  max ‖x - xStar‖ ‖xNext - xStar‖

/-- The neighborhood form of `(5.4.133)`: with
`μ = ‖(quasiNewtonHessianMatrix f h.xStar)⁻¹‖`, one has
`μ * h.γ * σ(x, xNext) ≤ 1 / 3` for all `x`, `xNext` in some ball about `h.xStar`. -/
def bfgsOneThirdConditionInNeighborhood
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : Prop :=
  ∃ ρ > 0, ∀ x xNext,
    x ∈ Metric.ball h.xStar ρ →
    xNext ∈ Metric.ball h.xStar ρ →
      ‖bfgsReferenceInverse h‖ * h.γ * bfgsSigma x xNext h.xStar ≤ (1 / 3 : ℝ)

/-- An admissible small inverse-BFGS start `(x0, H0)` with positive-definite seed matrix `H0`
admits a full-step BFGS run on `D`, every such run converges linearly to `xStar`, and summable
iterate errors force the little-`o` superlinear refinement. This packages the source conclusion
of Theorem 5.4.22 into named fields rather than a single large conjunction. -/
structure InverseBFGSSmallStartConvergence
    (D : Set Point) (f : Point → ℝ) (xStar x0 : Point) (H0 : MatrixN) : Prop where
  seed_posDef : H0.PosDef
  exists_method :
    ∃ A : GeneralQuasiNewtonMethod f,
      A.x0 = x0 ∧ A.matrix0 = H0 ∧ A.IsFullStepBFGSOn D
  linear :
    ∀ A : GeneralQuasiNewtonMethod f,
      A.x0 = x0 →
      A.matrix0 = H0 →
      A.IsFullStepBFGSOn D →
      LinearlyConvergesTo A xStar
  qSuperlinear :
    ∀ A : GeneralQuasiNewtonMethod f,
      A.x0 = x0 →
      A.matrix0 = H0 →
      A.IsFullStepBFGSOn D →
      Summable (fun k ↦ ‖A k - xStar‖) →
        ((fun k ↦ ‖A (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖A k - xStar‖)

theorem InverseBFGSSmallStartConvergence.to_exists_linear_and_qSuperlinear
    {D : Set Point} {f : Point → ℝ} {xStar x0 : Point} {H0 : MatrixN}
    (h : InverseBFGSSmallStartConvergence D f xStar x0 H0) :
    (∃ A : GeneralQuasiNewtonMethod f,
      A.x0 = x0 ∧ A.matrix0 = H0 ∧ A.IsFullStepBFGSOn D) ∧
      (∀ A : GeneralQuasiNewtonMethod f,
        A.x0 = x0 →
        A.matrix0 = H0 →
        A.IsFullStepBFGSOn D →
        LinearlyConvergesTo A xStar) ∧
      ∀ A : GeneralQuasiNewtonMethod f,
        A.x0 = x0 →
        A.matrix0 = H0 →
        A.IsFullStepBFGSOn D →
        Summable (fun k ↦ ‖A k - xStar‖) →
          ((fun k ↦ ‖A (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖A k - xStar‖) :=
  ⟨h.exists_method, h.linear, h.qSuperlinear⟩

/-- Helper for Chapter05 Theorem 5.4.22: the BFGS one-third condition is literally the DFP
one-third condition on the same frozen Hessian data. -/
theorem dfpOneThirdConditionInNeighborhood_iff_bfgsOneThirdConditionInNeighborhood
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    dfpOneThirdConditionInNeighborhood h ↔ bfgsOneThirdConditionInNeighborhood h := by
  -- Unfold both source surfaces; the frozen Hessian and the local `σ` term are identical.
  simp [dfpOneThirdConditionInNeighborhood, bfgsOneThirdConditionInNeighborhood,
    dfpReferenceHessian, bfgsReferenceInverse, dfpSigma, bfgsSigma]

/-- Helper for Chapter05 Theorem 5.4.22: the positive square root of a positive-definite
matrix is again positive definite. -/
theorem posDef_sqrt_of_posDef
    (G : MatrixN) (hG : G.PosDef) :
    (CFC.sqrt G).PosDef := by
  have hS_semidef : (CFC.sqrt G).PosSemidef := by
    exact (Matrix.nonneg_iff_posSemidef).mp (CFC.sqrt_nonneg G)
  have hS_det_ne_zero : (CFC.sqrt G).det ≠ 0 := by
    rw [Matrix.PosSemidef.det_sqrt hG.posSemidef]
    simpa using (Real.sqrt_ne_zero'.mpr hG.det_pos : Real.sqrt G.det ≠ 0)
  exact (hS_semidef.posDef_iff_det_ne_zero).2 hS_det_ne_zero

/-- Helper for Chapter05 Theorem 5.4.22: the source BFGS start norm is the weighted Frobenius
norm with square-root weight `√G`. -/
theorem bfgsMatrixNorm_eq_weightedFrobeniusNorm
    (G E : MatrixN) (hG : G.PosDef) :
    bfgsMatrixNorm G E = weightedFrobeniusNorm (CFC.sqrt G) E := by
  let S : MatrixN := CFC.sqrt G
  have hS_symm : S.IsSymm := by
    have hS_herm : S.IsHermitian := IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg G)
    exact (Matrix.isHermitian_iff_isSymm).1 hS_herm
  have hS_sq : S * S = G := by
    dsimp [S]
    simpa [pow_two] using CFC.sq_sqrt G hG.posSemidef.nonneg
  rw [bfgsMatrixNorm, weightedFrobeniusNorm_eq, frobeniusMatrixNorm_eq_sqrt_trace]
  -- Rewrite the Frobenius trace of `√G * E * √G` to the source BFGS trace formula.
  congr 1
  symm
  calc
    Matrix.trace (((S * E * S).transpose) * (S * E * S))
        = Matrix.trace (S * E.transpose * S * S * E * S) := by
            simp [Matrix.transpose_mul, hS_symm.eq, Matrix.mul_assoc]
    _ = Matrix.trace (E.transpose * S * S * E * S * S) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_comm S (E.transpose * S * S * E * S))
    _ = Matrix.trace ((S * S) * E * (S * S) * E.transpose) := by
          simpa [Matrix.mul_assoc] using
            (Matrix.trace_mul_comm E.transpose ((S * S) * E * (S * S)))
    _ = Matrix.trace (G * E * G * E.transpose) := by
          simp [hS_sq]

/-- Helper for Chapter05 Theorem 5.4.22: any abstract matrix norm is locally stronger than the
ambient `ℓ₂` operator norm on finite-dimensional matrix space. -/
theorem exists_l2OperatorBall_lt_of_matrixNorm_lt
    (N : MatrixN → ℝ) (hN : IsMatrixNorm N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : MatrixN, N A < δ → ‖A‖ < ε := by
  letI : IsMatrixNorm N := hN
  let e := WrappedMatrix.linearEquiv (n := n) (N := N)
  have hcont : Continuous e := LinearMap.continuous_of_finiteDimensional e.toLinearMap
  have hpre :
      e ⁻¹' Metric.ball (0 : MatrixN) ε ∈ nhds (0 : WrappedMatrix n N) := by
    exact hcont.continuousAt (Metric.ball_mem_nhds (0 : MatrixN) hε)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hδmem⟩
  refine ⟨δ, hδ, ?_⟩
  intro A hA
  have hAw : ‖(⟨A⟩ : WrappedMatrix n N)‖ < δ := by
    change N A < δ
    simpa using hA
  have hAw_mem : (⟨A⟩ : WrappedMatrix n N) ∈ Metric.ball (0 : WrappedMatrix n N) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hAw
  have hImage_mem : e ⟨A⟩ ∈ Metric.ball (0 : MatrixN) ε := hδmem hAw_mem
  have hImage : ‖e ⟨A⟩‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hImage_mem
  change ‖A‖ < ε at hImage
  exact hImage

/-- Helper for Chapter05 Theorem 5.4.22: every abstract matrix norm is locally controlled by the
ambient `ℓ₂` operator norm on finite-dimensional matrix space. -/
theorem exists_matrixNorm_lt_of_l2OperatorBall_lt
    (N : MatrixN → ℝ) (hN : IsMatrixNorm N)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ A : MatrixN, ‖A‖ < δ → N A < ε := by
  letI : IsMatrixNorm N := hN
  let e := WrappedMatrix.linearEquiv (n := n) (N := N)
  have hcont : Continuous e.symm := LinearMap.continuous_of_finiteDimensional e.symm.toLinearMap
  have hpre :
      e.symm ⁻¹' Metric.ball (0 : WrappedMatrix n N) ε ∈ nhds (0 : MatrixN) := by
    exact hcont.continuousAt (Metric.ball_mem_nhds (0 : WrappedMatrix n N) hε)
  rcases Metric.mem_nhds_iff.mp hpre with ⟨δ, hδ, hδmem⟩
  refine ⟨δ, hδ, ?_⟩
  intro A hA
  have hABall : A ∈ Metric.ball (0 : MatrixN) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hA
  have hImage_mem : e.symm A ∈ Metric.ball (0 : WrappedMatrix n N) ε := hδmem hABall
  have hImage : ‖(e.symm A : WrappedMatrix n N)‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hImage_mem
  change N A < ε at hImage
  exact hImage

/-- Helper for Chapter05 Theorem 5.4.22: for a positive-definite matrix `G`, the source BFGS
start norm `bfgsMatrixNorm G` is a matrix norm because it agrees with the weighted Frobenius
norm for the positive-definite weight `CFC.sqrt G`. -/
theorem bfgsMatrixNorm_isMatrixNorm
    (G : MatrixN) (hG : G.PosDef) :
    IsMatrixNorm (fun E : MatrixN ↦ bfgsMatrixNorm G E) := by
  have hEq :
      (fun E : MatrixN ↦ bfgsMatrixNorm G E) =
        weightedFrobeniusNorm (CFC.sqrt G) := by
    funext E
    exact bfgsMatrixNorm_eq_weightedFrobeniusNorm G E hG
  simpa [hEq] using
    Matrix.weightedFrobeniusNorm_isMatrixNorm_of_posDef (CFC.sqrt G) (posDef_sqrt_of_posDef G hG)

/-- Helper for Chapter05 Theorem 5.4.22: for a positive-definite matrix `G`, the source DFP
matrix norm `dfpMatrixNorm G` is the weighted `ℓ₂` matrix norm with weight `G⁻¹`. -/
theorem dfpMatrixNorm_isMatrixNorm
    (G : MatrixN) (hG : G.PosDef) :
    IsMatrixNorm (fun E : MatrixN ↦ dfpMatrixNorm G E) := by
  have hEq :
      (fun E : MatrixN ↦ dfpMatrixNorm G E) =
        Matrix.weightedL2MatrixNorm G⁻¹ := by
    funext E
    simpa [dfpMatrixNorm] using (Matrix.weightedL2MatrixNorm_eq (G⁻¹) E).symm
  simpa [hEq] using
    Matrix.weightedL2MatrixNorm_isMatrixNorm_of_posDef G⁻¹ hG.inv

/-- Helper for Chapter05 Theorem 5.4.22: the matrix corresponding to the inverse Fréchet
derivative of `F` at `x`, transported through the Euclidean matrix/operator equivalence. -/
private abbrev fderivInverseMatrix (F : Point → Point) (x : Point) : MatrixN :=
  (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point).symm
    (fderiv ℝ F x).inverse

/-- Helper for Chapter05 Theorem 5.4.22: transporting the initial inverse-matrix error through
`Matrix.toEuclideanCLM` gives the operator-norm error used by the inverse-side Chapter 5 API. -/
private theorem matrixToOperator_initialError_norm_eq
    {D : Set Point}
    (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (H0 : MatrixN) :
    ‖matrixToOperator H0 - hF.referenceInverse‖ =
      ‖H0 - fderivInverseMatrix F hF.xStar‖ := by
  -- Rewrite the reference inverse through the matrix/operator equivalence, then compare norms.
  have href :
      hF.referenceInverse = matrixToOperator (fderivInverseMatrix F hF.xStar) := by
    simp [HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse]
  rw [href, ← map_sub]
  simpa [matrixToOperator] using
    (Matrix.l2_opNorm_toEuclideanCLM (H0 - fderivInverseMatrix F hF.xStar))

/-- Helper for Chapter05 Theorem 5.4.22: transporting a Jacobian-side operator error through
`operatorToMatrix` gives the matrix norm used by the Hessian-side comparison theorem. -/
private theorem operatorToMatrix_jacobianError_norm_eq
    {D : Set Point}
    (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    (B : Operator) :
    ‖operatorToMatrix B - broydenJacobian F hF.xStar‖ =
      ‖B - fderiv ℝ F hF.xStar‖ := by
  -- Rewrite the derivative through the transport equivalence and compare norms once.
  have href : fderiv ℝ F hF.xStar = matrixToOperator (broydenJacobian F hF.xStar) := by
    simp [broydenJacobian]
  rw [href, ← map_sub]
  simpa [matrixToOperator] using
    (Matrix.l2_opNorm_toEuclideanCLM (operatorToMatrix B - broydenJacobian F hF.xStar)).symm

/-- Helper for Chapter05 Theorem 5.4.22: sufficiently small inverse-side matrix error forces the
initial matrix to be invertible and its Jacobian-side inverse approximation to satisfy the
small-start bound used on the DFP side. -/
private lemma inverseInitialError_transfer
    (D : Set Point) (F : Point → Point)
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {δB : ℝ} (hδB : 0 < δB) :
    ∃ δH > 0, ∀ ⦃H0 : MatrixN⦄,
      ‖H0 - fderivInverseMatrix F hF.xStar‖ < δH →
        (matrixToOperator H0).IsInvertible ∧
          ‖operatorToMatrix (matrixToOperator H0).inverse - broydenJacobian F hF.xStar‖ < δB := by
  let Href : Operator := hF.referenceInverse
  let eRef : Point ≃L[ℝ] Point :=
    Classical.choose (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible)
  have heRef : (eRef : Operator) = Href :=
    Classical.choose_spec (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible)
  have hInvertibleNear :
      Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (Point ≃L[ℝ] Point) → Operator) ∈
        nhds Href := by
    simpa [Href, heRef] using ContinuousLinearEquiv.nhds eRef
  have hInverseContinuous :
      ContinuousAt (fun A : Operator ↦ A.inverse) Href := by
    exact
      (ContinuousLinearMap.IsInvertible.inverse hF.fderiv_isInvertible
        |>.contDiffAt_map_inverse (𝕜 := ℝ) (n := 1)).continuousAt
  have hInverseClose :
      {A : Operator | ‖A.inverse - fderiv ℝ F hF.xStar‖ < δB} ∈ nhds Href := by
    have hRefInv : Href.inverse = fderiv ℝ F hF.xStar := by
      simp [Href, HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse,
        ContinuousLinearMap.IsInvertible.inverse_inverse hF.fderiv_isInvertible]
    have hBall : Metric.ball Href.inverse δB ∈ nhds Href.inverse :=
      Metric.ball_mem_nhds _ hδB
    have hPre := hInverseContinuous hBall
    simpa [Set.preimage, hRefInv, Metric.mem_ball, dist_eq_norm, Href,
      HasQuasiNewtonLocalConvergenceAssumptions.referenceInverse,
      ContinuousLinearMap.IsInvertible.inverse_inverse hF.fderiv_isInvertible] using hPre
  rcases Metric.mem_nhds_iff.mp hInvertibleNear with ⟨ρInv, hρInv, hρInv_mem⟩
  rcases Metric.mem_nhds_iff.mp hInverseClose with ⟨ρClose, hρClose, hρClose_mem⟩
  refine ⟨min ρInv ρClose, lt_min hρInv hρClose, ?_⟩
  intro H0 hH0
  have hH0op :
      ‖matrixToOperator H0 - Href‖ < min ρInv ρClose := by
    simpa [Href, matrixToOperator_initialError_norm_eq (D := D) F hF H0] using hH0
  have hMemInv :
      matrixToOperator H0 ∈
        Set.range (ContinuousLinearEquiv.toContinuousLinearMap : (Point ≃L[ℝ] Point) → Operator) :=
    hρInv_mem <| by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hH0op (min_le_left _ _)
  have hH0invertible : (matrixToOperator H0).IsInvertible := by
    rcases hMemInv with ⟨e, he⟩
    simpa [he] using (ContinuousLinearMap.isInvertible_equiv (f := e))
  have hInverseOpClose :
      ‖(matrixToOperator H0).inverse - fderiv ℝ F hF.xStar‖ < δB :=
    hρClose_mem <| by
      simpa [Metric.mem_ball, dist_eq_norm] using lt_of_lt_of_le hH0op (min_le_right _ _)
  refine ⟨hH0invertible, ?_⟩
  simpa [operatorToMatrix_jacobianError_norm_eq (D := D) F hF ((matrixToOperator H0).inverse)]
    using hInverseOpClose

/-- Helper for Chapter05 Theorem 5.4.22: for a positive-definite matrix, transporting to the
operator inverse and back to matrices recovers the usual matrix inverse. -/
theorem inverseBfgs_operatorToMatrix_matrixToOperator_inverse_eq_inv
    {H : MatrixN} (hH : H.PosDef) :
    operatorToMatrix (matrixToOperator H).inverse = H⁻¹ := by
  let _ : Invertible H := hH.isUnit.invertible
  have hInvOp : (matrixToOperator H).inverse = matrixToOperator (H⁻¹) := by
    apply ContinuousLinearMap.inverse_eq
    · ext x i
      simp [matrixToOperator, Matrix.mulVec_mulVec, Matrix.one_mulVec]
    · ext x i
      simp [matrixToOperator, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  simpa using congrArg operatorToMatrix hInvOp

/-- Helper for Chapter05 Theorem 5.4.22: the Euclidean matrix of
`fderiv ℝ (gradient f) h.xStar` is exactly the frozen DFP reference Hessian. -/
theorem operatorToMatrix_fderivGradient_eq_dfpReferenceHessian
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    operatorToMatrix (fderiv ℝ (gradient f) h.xStar) = dfpReferenceHessian h := by
  rw [(gradientHasFDerivAt_quasiNewtonHessianMatrix
    (f := f) (x := h.xStar)
    (h.contDiffOn.contDiffAt (h.open_domain.mem_nhds h.xStar_mem))).fderiv]
  simp [dfpReferenceHessian]

/-- Helper for Chapter05 Theorem 5.4.22: the inverse matrix of the frozen derivative
`fderiv ℝ (gradient f) h.xStar` is the BFGS reference inverse `bfgsReferenceInverse h`. -/
theorem fderivInverseMatrix_gradient_eq_bfgsReferenceInverse
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    fderivInverseMatrix (gradient f) h.xStar = bfgsReferenceInverse h := by
  let G : MatrixN := quasiNewtonHessianMatrix f h.xStar
  have hDeriv :
      fderiv ℝ (gradient f) h.xStar = matrixToOperator G := by
    have hDeriv_raw :=
      (gradientHasFDerivAt_quasiNewtonHessianMatrix
        (f := f) (x := h.xStar)
        (h.contDiffOn.contDiffAt (h.open_domain.mem_nhds h.xStar_mem))).fderiv
    change fderiv ℝ (gradient f) h.xStar = matrixToOperator G
    exact hDeriv_raw
  change operatorToMatrix (fderiv ℝ (gradient f) h.xStar).inverse = bfgsReferenceInverse h
  rw [hDeriv]
  simpa [G, bfgsReferenceInverse] using
    inverseBfgs_operatorToMatrix_matrixToOperator_inverse_eq_inv h.xStar_hessian_posDef

/-- Helper for Chapter05 Theorem 5.4.22: sufficiently small inverse-side `ℓ₂` operator error
around `bfgsReferenceInverse h = (dfpReferenceHessian h)⁻¹` forces the DFP matrix-norm
small-start condition for the inverse seed `H0⁻¹`. -/
theorem inverseInitialL2Error_to_dfpInitialError
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {η : ℝ} (hη : 0 < η) :
    ∃ δH > 0, ∀ ⦃H0 : MatrixN⦄,
      ‖H0 - bfgsReferenceInverse h‖ < δH →
      H0.PosDef →
      dfpMatrixNorm (dfpReferenceHessian h) (H0⁻¹ - dfpReferenceHessian h) < η := by
  let G : MatrixN := quasiNewtonHessianMatrix f h.xStar
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    h.toHasScaledQuasiNewtonLocalAssumptions.toHasQuasiNewtonLocalConvergenceAssumptions
      h.gradient_eq_zero
  have hLocal_xStar : hLocal.xStar = h.xStar := rfl
  have hG_pos : G.PosDef := by
    simpa [G] using h.xStar_hessian_posDef
  rcases exists_matrixNorm_lt_of_l2OperatorBall_lt
      (N := fun E : MatrixN ↦ dfpMatrixNorm G E) (dfpMatrixNorm_isMatrixNorm G hG_pos) hη with
    ⟨δB, hδB, hδB_to_dfp⟩
  rcases inverseInitialError_transfer
      (D := Metric.ball h.xStar h.ε) (F := gradient f) hLocal hδB with
    ⟨δH, hδH, htransfer⟩
  refine ⟨δH, hδH, ?_⟩
  intro H0 hH0 hH0_pos
  have hInvClose :
      ‖operatorToMatrix (matrixToOperator H0).inverse -
          broydenJacobian (gradient f) hLocal.xStar‖ < δB := by
    have hInit_l2 : ‖H0 - G⁻¹‖ < δH := by
      simpa [G, bfgsReferenceInverse] using hH0
    have hRefEq : fderivInverseMatrix (gradient f) hLocal.xStar = G⁻¹ := by
      rw [hLocal_xStar]
      simpa [G, bfgsReferenceInverse] using
        fderivInverseMatrix_gradient_eq_bfgsReferenceInverse h
    have hInit_transfer :
        ‖H0 - fderivInverseMatrix (gradient f) hLocal.xStar‖ < δH := by
      simpa [hRefEq] using hInit_l2
    have hTransferH0 :
        (matrixToOperator H0).IsInvertible ∧
          ‖operatorToMatrix (matrixToOperator H0).inverse -
              broydenJacobian (gradient f) hLocal.xStar‖ < δB :=
      htransfer (H0 := H0) hInit_transfer
    exact hTransferH0.2
  have hInvEq : operatorToMatrix (matrixToOperator H0).inverse = H0⁻¹ :=
    inverseBfgs_operatorToMatrix_matrixToOperator_inverse_eq_inv hH0_pos
  have hFDerivEq :
      broydenJacobian (gradient f) hLocal.xStar = dfpReferenceHessian h := by
    rw [hLocal_xStar]
    simpa [broydenJacobian] using
      operatorToMatrix_fderivGradient_eq_dfpReferenceHessian h
  simpa [G, dfpReferenceHessian, hInvEq, hFDerivEq] using
    hδB_to_dfp
      (operatorToMatrix (matrixToOperator H0).inverse - broydenJacobian (gradient f) hLocal.xStar)
      hInvClose

/-- Helper for Chapter05 Theorem 5.4.22: the inverse of the Hessian-form BFGS update is the
matching inverse-form BFGS update on the inverse seed. -/
theorem bfgsHessianUpdate_inv_eq_bfgsInverseUpdate
    (B : MatrixN) (hB : B.PosDef) (s y : Point) (hcurv : 0 < dotProduct s y) :
    (bfgsHessianUpdate B s y)⁻¹ = bfgsInverseUpdate B⁻¹ s y := by
  have hBsymm : B.IsSymm := by
    simpa [Matrix.isHermitian_iff_isSymm] using hB.isHermitian
  calc
    (bfgsHessianUpdate B s y)⁻¹ = (dfpInverseUpdate B y s)⁻¹ := by
        simpa using congrArg (fun M : MatrixN => M⁻¹)
          (bfgsHessianUpdate_eq_dfpInverseUpdate_swapped_local B hBsymm s y)
    _ = dfpDualHessianUpdate B⁻¹ y s := by
        simpa using
          dfpInverseUpdate_inv_eq_dfpDualHessianUpdate (hH := hB) y s
            (by simpa [dotProduct_comm] using hcurv)
    _ = bfgsInverseUpdate B⁻¹ s y := by
        simp [dfpDualHessianUpdate_eq_bfgsInverseUpdate]

/-- Helper for Chapter05 Theorem 5.4.22: a stopping-aware Hessian-side DFP iteration transports
to the public inverse-form owner `IsFullStepBFGSOn` on the same quasi-Newton trajectory. -/
theorem DFPHessianIteration.isFullStepBFGSOn_toGeneralQuasiNewtonMethod
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianIteration D f) :
    A.toGeneralQuasiNewtonMethod.IsFullStepBFGSOn D := by
  refine
    { isBFGS := ?_
      iterates_mem := A.iterates_mem
      matrices_posDef := fun k ↦ by
        simpa [GeneralQuasiNewtonMethod.matrix] using (A.matrices_posDef k).inv
      full_step := fun k hk ↦ by
        have hg : A.g k ≠ 0 := by
          exact norm_pos_iff.mp (by simpa using hk)
        simpa [GeneralQuasiNewtonMethod.matrix, sub_eq_add_neg] using A.step_eq k hg }
  refine
    { epsilon_eq_zero := rfl
      curvature_pos := fun k hk ↦ ?_
      bfgs_update := fun k hk ↦ ?_ }
  · have hg : A.g k ≠ 0 := by
      exact norm_pos_iff.mp (by simpa using hk)
    simpa using A.secant_curvature_pos k hg
  · have hg : A.g k ≠ 0 := by
      exact norm_pos_iff.mp (by simpa using hk)
    let s : Point := A (k + 1) - A k
    let y : Point := A.g (k + 1) - A.g k
    simpa [GeneralQuasiNewtonMethod.matrix, s, y, A.dfp_update k hg] using
      bfgsHessianUpdate_inv_eq_bfgsInverseUpdate (A.B k) (A.matrices_posDef k) s y
        (A.secant_curvature_pos k hg)

/-- Helper for Chapter05 Theorem 5.4.22: two full-step inverse-BFGS runs with the same start
data generate the same iterate sequence. Matrix equality is only needed on the nonterminal
prefix where the BFGS update is active. -/
theorem fullStepBfgs_eq_of_sameInitialData
    {D : Set Point} {f : Point → ℝ}
    {A B : GeneralQuasiNewtonMethod f}
    (hA : A.IsFullStepBFGSOn D)
    (hB : B.IsFullStepBFGSOn D)
    (hx0 : A.x0 = B.x0)
    (hH0 : A.matrix0 = B.matrix0) :
    ∀ k : ℕ, A k = B k := by
  -- Induct on the stage. Before termination, both runs use the same full step and BFGS update;
  -- after termination, both gradients are zero and the iterates stay frozen.
  let P : ℕ → Prop := fun k ↦
    A k = B k ∧ (A.g k = 0 ∨ A.matrix k = B.matrix k)
  have hP : ∀ k : ℕ, P k := by
    intro k
    induction k with
    | zero =>
        refine ⟨hx0, Or.inr ?_⟩
        simpa using hH0
    | succ k hk =>
        rcases hk with ⟨hxk, hkState⟩
        have hgk : A.g k = B.g k := by
          -- The recorded gradients are canonical gradients at the common iterate.
          rw [← A.gradient_eq k, hxk, B.gradient_eq k]
        cases hkState with
        | inl hZero =>
            have hTermA : A.terminatedAt k := by
              simp [GeneralQuasiNewtonMethod.terminatedAt, hA.epsilon_eq_zero, hZero]
            have hZeroB : B.g k = 0 := by simpa [hgk] using hZero
            have hTermB : B.terminatedAt k := by
              simp [GeneralQuasiNewtonMethod.terminatedAt, hB.epsilon_eq_zero, hZeroB]
            have hxsuccA : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTermA
            have hxsuccB : B (k + 1) = B k := B.x_eq_succ_of_terminatedAt hTermB
            have hgsuccA : A.g (k + 1) = 0 := by
              simpa [hZero] using A.g_eq_succ_of_terminatedAt hTermA
            -- Once both runs terminate, the next iterate is already forced and the next gradient
            -- stays zero as well.
            refine ⟨by rw [hxsuccA, hxsuccB, hxk], Or.inl hgsuccA⟩
        | inr hMatrix =>
            by_cases hZero : A.g k = 0
            · have hTermA : A.terminatedAt k := by
                simp [GeneralQuasiNewtonMethod.terminatedAt, hA.epsilon_eq_zero, hZero]
              have hZeroB : B.g k = 0 := by simpa [hgk] using hZero
              have hTermB : B.terminatedAt k := by
                simp [GeneralQuasiNewtonMethod.terminatedAt, hB.epsilon_eq_zero, hZeroB]
              have hxsuccA : A (k + 1) = A k := A.x_eq_succ_of_terminatedAt hTermA
              have hxsuccB : B (k + 1) = B k := B.x_eq_succ_of_terminatedAt hTermB
              have hgsuccA : A.g (k + 1) = 0 := by
                simpa [hZero] using A.g_eq_succ_of_terminatedAt hTermA
              refine ⟨by rw [hxsuccA, hxsuccB, hxk], Or.inl hgsuccA⟩
            · have hNotStoppedA : A.ε < ‖A.g k‖ := by
                rw [hA.epsilon_eq_zero]
                exact norm_pos_iff.mpr hZero
              have hNotStoppedB : B.ε < ‖B.g k‖ := by
                rw [hB.epsilon_eq_zero]
                simpa [hgk] using (norm_pos_iff.mpr hZero)
              obtain ⟨_, _, hxsuccA, hcurvA, hupdateA⟩ := hA.stepSpec hNotStoppedA
              obtain ⟨_, _, hxsuccB, _, hupdateB⟩ := hB.stepSpec hNotStoppedB
              have hxsucc : A (k + 1) = B (k + 1) := by
                -- On the live prefix the same iterate, gradient, and matrix force the same step.
                calc
                  A (k + 1) = A k - (A.matrix k).toEuclideanLin (A.g k) := hxsuccA
                  _ = B k - (B.matrix k).toEuclideanLin (B.g k) := by rw [hxk, hMatrix, hgk]
                  _ = B (k + 1) := hxsuccB.symm
              have hMatrixSucc : A.matrix (k + 1) = B.matrix (k + 1) := by
                -- The BFGS update is deterministic once the live-prefix data agree.
                calc
                  A.matrix (k + 1)
                      = bfgsInverseUpdate
                          (A.matrix k) (A (k + 1) - A k) (A.g (k + 1) - A.g k) := hupdateA
                  _ = bfgsInverseUpdate
                        (B.matrix k) (B (k + 1) - B k) (B.g (k + 1) - B.g k) := by
                        rw [hMatrix, hxsucc, hxk]
                        rw [show A.g (k + 1) = B.g (k + 1) by
                          rw [← A.gradient_eq (k + 1), hxsucc, B.gradient_eq (k + 1)]]
                        rw [hgk]
                  _ = B.matrix (k + 1) := hupdateB.symm
              exact ⟨hxsucc, Or.inr hMatrixSucc⟩
  intro k
  exact (hP k).1

/-- Helper for Chapter05 Theorem 5.4.22: small inverse-side weighted error forces the DFP
initial Hessian-side weighted error for the seed `H0⁻¹`. -/
theorem inverseBfgsInitialError_to_dfpInitialError
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ ⦃H0 : MatrixN⦄,
      bfgsMatrixNorm (quasiNewtonHessianMatrix f h.xStar) (H0 - bfgsReferenceInverse h) < δ →
      H0.PosDef →
      dfpMatrixNorm (dfpReferenceHessian h) (H0⁻¹ - dfpReferenceHessian h) < η := by
  let G : MatrixN := quasiNewtonHessianMatrix f h.xStar
  have hG_pos : G.PosDef := by
    simpa [G] using h.xStar_hessian_posDef
  rcases inverseInitialL2Error_to_dfpInitialError h hη with ⟨δH, hδH, htransfer⟩
  rcases exists_l2OperatorBall_lt_of_matrixNorm_lt
      (N := fun E : MatrixN ↦ bfgsMatrixNorm G E) (bfgsMatrixNorm_isMatrixNorm G hG_pos) hδH with
    ⟨δ, hδ, hδ_to_l2⟩
  refine ⟨δ, hδ, ?_⟩
  intro H0 hH0 hH0_pos
  have hInit_l2 : ‖H0 - G⁻¹‖ < δH := by
    simpa [G, bfgsReferenceInverse] using hδ_to_l2 (H0 - G⁻¹) hH0
  exact htransfer hInit_l2 hH0_pos

/-- Helper for Chapter05 Theorem 5.4.22: a DFP small-start superlinear package yields the
corresponding inverse-BFGS small-start package by transporting one witness run and then using
same-start uniqueness for all other inverse-BFGS runs. -/
theorem inverseBfgsSmallStartConvergence_of_dfpSmallStart
    {D : Set Point} {f : Point → ℝ} {x0 : Point} {H0 : MatrixN}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (hsmall : DFPSmallStartSuperlinearConvergence D f h.xStar x0 H0⁻¹)
    (hH0 : H0.PosDef) :
    InverseBFGSSmallStartConvergence D f h.xStar x0 H0 := by
  rcases hsmall.exists_run with ⟨Bdfp, hxB, hB0, hBlinear⟩
  let B : GeneralQuasiNewtonMethod f := Bdfp.toGeneralQuasiNewtonMethod
  have hB_full : B.IsFullStepBFGSOn D :=
    Bdfp.isFullStepBFGSOn_toGeneralQuasiNewtonMethod
  have hB_x0 : B.x0 = x0 := by
    simpa [B, GeneralQuasiNewtonMethod.x0] using Bdfp.x_zero.trans hxB
  have hB_H0 : B.matrix0 = H0 := by
    let _ := hH0.isUnit.invertible
    -- The DFP seed `H0⁻¹` becomes the inverse-BFGS seed `H0` after transport.
    calc
      B.matrix0 = (Bdfp.B0)⁻¹ := by
        change Bdfp.toGeneralQuasiNewtonMethod.matrix0 = (Bdfp.B0)⁻¹
        exact Bdfp.toGeneralQuasiNewtonMethod_matrix0
      _ = (H0⁻¹)⁻¹ := by rw [hB0]
      _ = H0 := by simp
  refine
    { seed_posDef := hH0
      exists_method := ⟨B, hB_x0, hB_H0, hB_full⟩
      linear := ?_
      qSuperlinear := ?_ }
  · intro A hxA hHA hA
    have hBlinear' : LinearlyConvergesTo B h.xStar := by
      simpa [B] using hBlinear
    have hEq : ∀ k : ℕ, A k = B k :=
      fullStepBfgs_eq_of_sameInitialData hA hB_full
        (hxA.trans hB_x0.symm) (hHA.trans hB_H0.symm)
    -- The transported witness is already linearly convergent, and same-start uniqueness moves
    -- that conclusion to every inverse-BFGS run from the same initial data.
    rcases hBlinear' with ⟨C, q, hC, hq, hbound⟩
    refine ⟨C, q, hC, hq, ?_⟩
    intro k
    simpa [hEq k] using hbound k
  · intro A hxA hHA hA _hsum
    have hEq : ∀ k : ℕ, A k = B k :=
      fullStepBfgs_eq_of_sameInitialData hA hB_full
        (hxA.trans hB_x0.symm) (hHA.trans hB_H0.symm)
    have hBsuper :
        HasSuperlinearConvergenceTo B h.xStar := by
      simpa [B] using hsmall.superlinear Bdfp hxB hB0
    -- The DFP superlinear witness is already stronger than the theorem's conditional clause.
    have hNextEq :
        (fun k ↦ ‖A (k + 1) - h.xStar‖) = fun k ↦ ‖B (k + 1) - h.xStar‖ := by
      funext k
      rw [hEq (k + 1)]
    have hCurrEq :
        (fun k ↦ ‖A k - h.xStar‖) = fun k ↦ ‖B k - h.xStar‖ := by
      funext k
      rw [hEq k]
    simpa [hNextEq, hCurrEq] using hBsuper.isLittleO

/-- Chapter05 Theorem 5.4.22 (statement tag
`sun_yuan_otm_ch05_theorem_5_4_22_0270`): let `f : ℝ^n → ℝ` satisfy
`HasQuasiNewtonStrongLocalMinimizerAssumptions D f`; assume the neighborhood one-third
condition `bfgsOneThirdConditionInNeighborhood h`, i.e. `(5.4.133)` with
`μ = ‖∇²f(h.xStar)⁻¹‖`, `σ(x, xNext) = max {‖x - h.xStar‖, ‖xNext - h.xStar‖}`.
Then there exist `ε > 0` and `δ > 0` such that every initial pair `(x0, H0)` with
`‖x0 - h.xStar‖ < ε` and
`bfgsMatrixNorm (quasiNewtonHessianMatrix f h.xStar) (H0 - bfgsReferenceInverse h) < δ`
and admissible positive-definite seed matrix `H0`
admits a well-defined full-step BFGS run on `D`, every such run converges linearly to
`h.xStar`, and summable error norms imply the little-`o` superlinear refinement. The run owner
is the canonical `GeneralQuasiNewtonMethod`, and the theorem-specific BFGS hypotheses are
recorded by `GeneralQuasiNewtonMethod.IsFullStepBFGSOn`. -/
theorem inverseBfgsMethod_converges_of_small_initial_errors
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : bfgsOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 H0,
      ‖x0 - h.xStar‖ < ε →
      bfgsMatrixNorm (quasiNewtonHessianMatrix f h.xStar) (H0 - bfgsReferenceInverse h) < δ →
      H0.PosDef →
      InverseBFGSSmallStartConvergence D f h.xStar x0 H0 := by
  have h_oneThird_dfp : dfpOneThirdConditionInNeighborhood h := by
    exact
      (dfpOneThirdConditionInNeighborhood_iff_bfgsOneThirdConditionInNeighborhood h).2 h_oneThird
  rcases dfpMethod_tendsto_and_superlinear_of_small_initial_errors D f h h_oneThird_dfp with
    ⟨ε, hε, η, hη, hsmallDfp⟩
  rcases inverseBfgsInitialError_to_dfpInitialError h hη with ⟨δ, hδ, hδ_to_dfp⟩
  refine ⟨ε, hε, δ, hδ, ?_⟩
  intro x0 H0 hx0 hH0 hH0_pos
  have hDfpSeed :
      dfpMatrixNorm (dfpReferenceHessian h) (H0⁻¹ - dfpReferenceHessian h) < η :=
    hδ_to_dfp hH0 hH0_pos
  have hsmall :
      DFPSmallStartSuperlinearConvergence D f h.xStar x0 H0⁻¹ :=
    hsmallDfp x0 H0⁻¹ hx0 hDfpSeed hH0_pos.inv
  -- Route correction: reuse the existing same-start uniqueness lemma on the inverse side, so the
  -- DFP witness only has to be transported once.
  exact inverseBfgsSmallStartConvergence_of_dfpSmallStart h hsmall hH0_pos

end Chapter05Theorem5422
