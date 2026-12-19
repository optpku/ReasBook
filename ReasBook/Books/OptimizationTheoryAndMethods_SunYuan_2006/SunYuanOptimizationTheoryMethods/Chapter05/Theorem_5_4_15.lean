/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_2_5
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_1_7
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_3_5
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_13.Transport
import SunYuanOptimizationTheoryMethods.Chapter05.Lemma_5_4_17
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_9
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Matrix.Order

noncomputable section

open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder

section Chapter05Theorem5415

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "Operator" => Point →L[ℝ] Point

-- Domain sampling:
-- * primary domain: local DFP convergence for Hessian-side quasi-Newton iterations;
-- * owner declarations reused here: `DFPHessianRun`, `DFPHessianIteration`,
--   `dfpReferenceHessian`, `dfpMatrixNorm`, and
--   `dfpOneThirdConditionInNeighborhood`, together with the repaired source-facing small-start
--   owner `DFPSmallStartConvergence`;
-- * layer choice: this file is source-facing for the DFP small-start theorem, while the
--   stopping-aware iteration owner lives in the item-owned foundation module
--   `Theorem_5_4_15.Iteration`;
-- * primitive data: the reusable stopping-aware owner is `DFPHessianIteration D f`, and the
--   prescribed initial data are imposed by the equalities `A.x0 = x0` and `A.B0 = B0`;
-- * derived API in this file is the source-facing local convergence theorem over that owner.

/- Chapter05 Theorem 5.4.15: let `f : ℝ^n → ℝ` satisfy
`HasQuasiNewtonStrongLocalMinimizerAssumptions D f`. Assume the neighborhood one-third
condition `dfpOneThirdConditionInNeighborhood h`, namely `(5.4.83)` with
`μ = ‖(∇²f(h.xStar))⁻¹‖` and `σ(x, xNext) = max {‖x - h.xStar‖, ‖xNext - h.xStar‖}`.
Then there exist `ε > 0` and `δ > 0` such that every initial pair `(x0, B0)` with
`‖x0 - h.xStar‖ < ε` and
`dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ` and positive-definite
seed matrix `B0`
admits a well-defined DFP iteration `(5.4.79)`-`(5.4.80)` on `D`, and the produced iterate
sequence converges linearly to `h.xStar`. The reusable owner
`DFPSmallStartConvergence` now records this conclusion through the stopping-aware Hessian-side
iteration owner `DFPHessianIteration`, so exact stationary seeds and nonstationary starts are
handled uniformly by one source-faithful surface. -/

/-- Helper for Chapter05 Theorem 5.4.15: the Hessian-side DFP update reuses the canonical
Chapter 5 Hessian BFGS update owner. -/
abbrev dfpHessianUpdate
    (B : MatrixN) (s y : Point) : MatrixN :=
  bfgsHessianUpdate B s y

/-- Helper for Chapter05 Theorem 5.4.15: the source-facing DFP update name is definitional
equal to the canonical Hessian BFGS update owner. -/
@[simp] theorem jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate
    (B : MatrixN) (s y : Point) :
    dfpHessianUpdate B s y = bfgsHessianUpdate B s y :=
  rfl

/-- Helper for Chapter05 Theorem 5.4.15: the frozen Hessian at `x*` is the Chapter 5 matrix
surface used by the DFP estimates. -/
def dfpReferenceHessian
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : MatrixN :=
  quasiNewtonHessianMatrix f h.xStar

/-- Helper for Chapter05 Theorem 5.4.15: the explicit Frobenius norm on `MatrixN`, used when the
file also needs the ambient `ℓ₂` operator norm for transport estimates. -/
def dfpFrobeniusNorm (M : MatrixN) : ℝ :=
  matrixFrobeniusNorm M

/-- Helper for Chapter05 Theorem 5.4.15: the DFP matrix norm is the inverse-weighted ambient
matrix norm used for the small-start condition. -/
def dfpMatrixNorm (A E : MatrixN) : ℝ :=
  ‖(((A⁻¹) * E * (A⁻¹)) : MatrixN)‖

/-- Helper for Chapter05 Theorem 5.4.15: the square-root-weighted DFP defect norm used for the
single-step DFP error estimates. -/
def dfpSqrtWeightedMatrixNorm (A E : MatrixN) : ℝ :=
  ‖((((CFC.sqrt A)⁻¹) * E * ((CFC.sqrt A)⁻¹)) : MatrixN)‖

/-- Helper for Chapter05 Theorem 5.4.15: the local error size is
`σ(x, xNext) = max {‖x - x*‖, ‖xNext - x*‖}`. -/
def dfpSigma (x xNext xStar : Point) : ℝ :=
  max ‖x - xStar‖ ‖xNext - xStar‖

/-- Helper for Chapter05 Theorem 5.4.15: the source one-third neighborhood condition from
`(5.4.83)` on the frozen DFP Hessian data. -/
def dfpOneThirdConditionInNeighborhood
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : Prop :=
  ∃ ρ > 0, ∀ x xNext,
    x ∈ Metric.ball h.xStar ρ →
    xNext ∈ Metric.ball h.xStar ρ →
      ‖(dfpReferenceHessian h)⁻¹‖ * h.γ * dfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ)

/-- Helper for Chapter05 Theorem 5.4.15: the normalized DFP angle `θ` from `(5.4.125)`, with
value `0` on the guarded zero-denominator branch. -/
def dfpErrorAngle (A B : MatrixN) (s : Point) : ℝ :=
  let weightedStep := Matrix.toEuclideanLin (CFC.sqrt A) s
  let denom := dfpSqrtWeightedMatrixNorm A (B - A) * ‖weightedStep‖
  if denom = 0 then 0
  else
    ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN))
        weightedStep‖ /
      denom

/-- Helper for Chapter05 Theorem 5.4.15: away from the guarded zero denominator, `dfpErrorAngle`
is exactly the weighted normalized defect ratio used in Lemma 5.4.17. -/
theorem dfpErrorAngle_eq_weightedRatio_of_den_ne_local
    (A B : MatrixN) (s : Point)
    (hden :
      dfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ ≠
        0) :
    dfpErrorAngle A B s =
      ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN))
          (Matrix.toEuclideanLin (CFC.sqrt A) s)‖ /
        (dfpSqrtWeightedMatrixNorm A (B - A) * ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖) := by
  simp [dfpErrorAngle, hden]

/-- Helper for Chapter05 Theorem 5.4.15: a Hessian-side DFP run stores iterates, Hessian
approximations, gradients, and the full DFP step/update equations on every stage. -/
structure DFPHessianRun
    (D : Set Point) (f : Point → ℝ) where
  B0 : MatrixN
  x : ℕ → Point
  B : ℕ → MatrixN
  g : ℕ → Point
  B_zero : B 0 = B0
  iterates_mem : ∀ k : ℕ, x k ∈ D
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  matrices_posDef : ∀ k : ℕ, (B k).PosDef
  step_eq : ∀ k : ℕ, x (k + 1) = x k - Matrix.toEuclideanLin ((B k)⁻¹) (g k)
  secant_curvature_pos :
    ∀ k : ℕ, 0 < dotProduct (x (k + 1) - x k) (g (k + 1) - g k)
  dfp_update :
    ∀ k : ℕ,
      B (k + 1) =
        dfpHessianUpdate (B k) (x (k + 1) - x k) (g (k + 1) - g k)

attribute [simp] DFPHessianRun.B_zero

/-- A Hessian-side DFP run can be used as its iterate sequence. -/
instance instCoeFunDFPHessianRun
    {D : Set Point} {f : Point → ℝ} :
    CoeFun (DFPHessianRun D f) (fun _ ↦ ℕ → Point) where
  coe A := A.x

namespace DFPHessianRun

/-- Evaluating a Hessian-side DFP run as a function returns its iterate sequence. -/
@[simp] theorem coe_apply
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The initial iterate of a Hessian-side DFP run is its stage `0` iterate. -/
abbrev x0
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianRun D f) : Point :=
  A 0

end DFPHessianRun

/-- Helper for Chapter05 Theorem 5.4.15: a stopping-aware Hessian-side DFP iteration follows
the active DFP formulas until a zero gradient is reached, then freezes both `x` and `B`. -/
structure DFPHessianIteration
    (D : Set Point) (f : Point → ℝ) where
  x0 : Point
  B0 : MatrixN
  x : ℕ → Point
  B : ℕ → MatrixN
  g : ℕ → Point
  x_zero : x 0 = x0
  B_zero : B 0 = B0
  iterates_mem : ∀ k : ℕ, x k ∈ D
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  matrices_posDef : ∀ k : ℕ, (B k).PosDef
  stationaryContinuation :
    ∀ k : ℕ, g k = 0 → x (k + 1) = x k ∧ B (k + 1) = B k
  step_eq :
    ∀ k : ℕ, g k ≠ 0 → x (k + 1) = x k - Matrix.toEuclideanLin ((B k)⁻¹) (g k)
  secant_curvature_pos :
    ∀ k : ℕ, g k ≠ 0 →
      0 < dotProduct (x (k + 1) - x k) (g (k + 1) - g k)
  dfp_update :
    ∀ k : ℕ, g k ≠ 0 →
      B (k + 1) =
        dfpHessianUpdate (B k) (x (k + 1) - x k) (g (k + 1) - g k)

attribute [simp] DFPHessianIteration.B_zero

/-- A stopping-aware Hessian-side DFP iteration can be used as its iterate sequence. -/
instance instCoeFunDFPHessianIteration
    {D : Set Point} {f : Point → ℝ} :
    CoeFun (DFPHessianIteration D f) (fun _ ↦ ℕ → Point) where
  coe A := A.x

namespace DFPHessianIteration

/-- Evaluating a stopping-aware Hessian-side DFP iteration as a function returns its iterate
sequence. -/
@[simp] theorem coe_apply
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianIteration D f) (k : ℕ) :
    A k = A.x k :=
  rfl

end DFPHessianIteration

/-- Helper for Chapter05 Theorem 5.4.15: a small DFP start admits a stopping-aware Hessian-side
DFP iteration, and every such iteration converges linearly to `xStar`. -/
class DFPSmallStartConvergence
    (D : Set Point) (f : Point → ℝ)
    (xStar : outParam Point) (x0 : Point) (B0 : MatrixN) :
    Prop where
  exists_run :
    ∃ A : DFPHessianIteration D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A xStar
  linear :
    ∀ A : DFPHessianIteration D f, A.x0 = x0 → A.B0 = B0 → LinearlyConvergesTo A xStar

namespace DFPSmallStartConvergence

/-- The small-start owner unfolds to the existence witness together with the universal linear
convergence clause. -/
theorem to_exists_and_forall
    {D : Set Point} {f : Point → ℝ}
    {xStar x0 : Point} {B0 : MatrixN}
    (h : DFPSmallStartConvergence D f xStar x0 B0) :
    (∃ A : DFPHessianIteration D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A xStar) ∧
      ∀ A : DFPHessianIteration D f, A.x0 = x0 → A.B0 = B0 → LinearlyConvergesTo A xStar :=
by
  -- The owner already stores the existence witness and the universal linear-convergence field.
  exact ⟨h.exists_run, h.linear⟩

end DFPSmallStartConvergence

/-- Helper for Chapter05 Theorem 5.4.15: the frozen DFP reference Hessian is exactly the
Fréchet derivative `fderiv ℝ (gradient f) h.xStar` written in the matrix owner used by the DFP
files. -/
theorem dfpReferenceHessian_fderivGradient
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (dfpReferenceHessian h)) =
      fderiv ℝ (gradient f) h.xStar := by
  -- The standing `C²` hypothesis at `xStar` lets us identify the derivative of `gradient f`
  -- with the Chapter 5 Hessian matrix surface.
  have hC2 : ContDiffAt ℝ 2 f h.xStar := by
    exact h.contDiffOn.contDiffAt (h.open_domain.mem_nhds h.xStar_mem)
  have hGradDeriv :
      HasFDerivAt (gradient f)
        ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f h.xStar))
        h.xStar :=
    gradientHasFDerivAt_quasiNewtonHessianMatrix hC2
  -- Rewrite the reference Hessian once into the derivative spelling expected by Theorem 5.4.9.
  simpa [dfpReferenceHessian] using
    hGradDeriv.fderiv.symm

/-- Helper for Chapter05 Theorem 5.4.15: every matrix norm on the finite-dimensional matrix
space is locally stronger than the ambient `ℓ₂` operator norm. -/
theorem matrixNormBall_subordinateToL2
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
    -- The wrapped norm is definitionally the chosen matrix norm `N`.
    change N A < δ
    simpa using hA
  have hAw_mem : (⟨A⟩ : WrappedMatrix n N) ∈ Metric.ball (0 : WrappedMatrix n N) δ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hAw
  have hImage_mem : e ⟨A⟩ ∈ Metric.ball (0 : MatrixN) ε := hδmem hAw_mem
  have hImage : ‖e ⟨A⟩‖ < ε := by
    simpa [Metric.mem_ball, dist_eq_norm] using hImage_mem
  change ‖A‖ < ε at hImage
  exact hImage

/-- Helper for Chapter05 Theorem 5.4.15: the source DFP matrix norm is an abstract matrix norm
once the frozen Hessian is positive definite. -/
theorem isMatrixNorm_dfpMatrixNorm
    (G : MatrixN) (hG : G.PosDef) :
    IsMatrixNorm (fun E : MatrixN ↦ dfpMatrixNorm G E) := by
  have hEq :
      (fun E : MatrixN ↦ dfpMatrixNorm G E) =
        Matrix.weightedL2MatrixNorm G⁻¹ := by
    funext E
    simpa [dfpMatrixNorm] using (Matrix.weightedL2MatrixNorm_eq (G⁻¹) E).symm
  simpa [hEq] using
    Matrix.weightedL2MatrixNorm_isMatrixNorm_of_posDef G⁻¹ hG.inv

/-- Helper for Chapter05 Theorem 5.4.15: sufficiently small DFP matrix-norm error implies the
operator-norm smallness at `fderiv ℝ (gradient f) h.xStar` needed by Theorem 5.4.9. -/
theorem dfpInitialOperatorError_of_matrixNormSmall
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {εOp : ℝ} (hεOp : 0 < εOp) :
    ∃ δ > 0, ∀ ⦃B0 : MatrixN⦄,
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) B0) -
          fderiv ℝ (gradient f) h.xStar‖ < εOp := by
  have hG_pos : (dfpReferenceHessian h).PosDef := by
    -- The frozen DFP reference Hessian is the positive-definite Hessian at `xStar`.
    simpa [dfpReferenceHessian] using h.xStar_hessian_posDef
  rcases
      matrixNormBall_subordinateToL2
        (N := fun E : MatrixN ↦ dfpMatrixNorm (dfpReferenceHessian h) E)
        (isMatrixNorm_dfpMatrixNorm (dfpReferenceHessian h) hG_pos)
        hεOp with
    ⟨δ, hδ, hδsmall⟩
  refine ⟨δ, hδ, ?_⟩
  intro B0 hB0
  have hMatrixClose : ‖B0 - dfpReferenceHessian h‖ < εOp := by
    -- First compare the source DFP norm with the ambient matrix operator norm.
    exact hδsmall (B0 - dfpReferenceHessian h) hB0
  have hNormEq :
      ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) B0) -
          fderiv ℝ (gradient f) h.xStar‖ =
        ‖B0 - dfpReferenceHessian h‖ := by
    -- Then rewrite the frozen derivative through the matrix/operator equivalence exactly once.
    rw [← dfpReferenceHessian_fderivGradient h, ← map_sub]
    simpa using Matrix.l2_opNorm_toEuclideanCLM (B0 - dfpReferenceHessian h)
  rw [hNormEq]
  exact hMatrixClose

/-- Helper for Chapter05 Theorem 5.4.15: applying `matrixToOperator M` to a vector agrees with
the standard Euclidean matrix action. -/
@[simp] private theorem matrixToOperator_apply
    (M : MatrixN) (z : Point) :
    matrixToOperator M z = Matrix.toEuclideanLin M z := by
  exact congrArg (fun T : Point →ₗ[ℝ] Point ↦ T z)
    (show matrixToOperator M = Matrix.toEuclideanLin M by
      simpa [matrixToOperator] using Matrix.coe_toEuclideanCLM_eq_toEuclideanLin M)

/-- Helper for Chapter05 Theorem 5.4.15: transporting a matrix difference through
`matrixToOperator` preserves the ambient `ℓ₂` operator norm. -/
theorem matrixToOperator_sub_norm_eq
    (M N : MatrixN) :
    ‖matrixToOperator M - matrixToOperator N‖ = ‖M - N‖ := by
  -- The matrix/operator equivalence is an isometry for the ambient operator norm.
  rw [← map_sub]
  simpa [matrixToOperator] using Matrix.l2_opNorm_toEuclideanCLM (M - N)

/-- Helper for Chapter05 Theorem 5.4.15: transporting an operator to a matrix and back through
`Matrix.toEuclideanLin` recovers the original operator. -/
@[simp] theorem operatorToMatrix_toEuclideanLin
    (B : Operator) :
    Matrix.toEuclideanLin (operatorToMatrix B) = B := by
  -- Rewrite the matrix transport to the ambient continuous linear map once, then forget
  -- continuity from both sides.
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact congrArg (fun T : Operator ↦ (T : Point →ₗ[ℝ] Point))
    (matrixToOperator_operatorToMatrix B)

/-- Helper for Chapter05 Theorem 5.4.15: for a positive-definite matrix, transporting to the
operator inverse and back to matrices recovers the ordinary matrix inverse. -/
theorem operatorToMatrix_matrixToOperator_inverse_eq_inv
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

/-- Helper for Chapter05 Theorem 5.4.15: a positive-definite matrix transports to an invertible
Euclidean operator. -/
theorem matrixToOperator_isInvertible_of_posDef
    {H : MatrixN} (hH : H.PosDef) :
    (matrixToOperator H).IsInvertible := by
  -- Positive definiteness gives an invertible matrix, and the transported matrix inverse is the
  -- two-sided inverse in the Euclidean operator model.
  let _ : Invertible H := hH.isUnit.invertible
  refine ContinuousLinearMap.IsInvertible.of_inverse (g := matrixToOperator H⁻¹) ?_ ?_
  · ext x i
    simp [matrixToOperator, Matrix.mulVec_mulVec, Matrix.one_mulVec]
  · ext x i
    simp [matrixToOperator, Matrix.mulVec_mulVec, Matrix.one_mulVec]

/-- Helper for Chapter05 Theorem 5.4.15: transporting a Jacobian-side operator error to matrices
measures exactly the same `ℓ₂` norm error against the frozen DFP reference Hessian. -/
theorem operatorToMatrix_dfpReferenceError_norm_eq
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (B : Operator) :
    ‖operatorToMatrix B - dfpReferenceHessian h‖ =
      ‖B - fderiv ℝ (gradient f) h.xStar‖ := by
  -- Rewrite the operator-side defect through the matrix/operator equivalence exactly once.
  calc
    ‖operatorToMatrix B - dfpReferenceHessian h‖
        = ‖matrixToOperator (operatorToMatrix B) - matrixToOperator (dfpReferenceHessian h)‖ := by
            symm
            simpa using
              matrixToOperator_sub_norm_eq (operatorToMatrix B) (dfpReferenceHessian h)
    _ = ‖B - fderiv ℝ (gradient f) h.xStar‖ := by
          simpa [dfpReferenceHessian_fderivGradient h]

/-- Helper for Chapter05 Theorem 5.4.15: the square-root-weighted DFP defect norm is controlled
by the ambient matrix operator norm with the fixed inverse-square-root weight as coefficient. -/
theorem dfpSqrtWeightedMatrixNorm_le_mul_norm
    {G E : MatrixN} :
    dfpSqrtWeightedMatrixNorm G E ≤ ‖(CFC.sqrt G)⁻¹‖ ^ (2 : ℕ) * ‖E‖ := by
  let S : MatrixN := CFC.sqrt G
  -- Apply submultiplicativity twice and keep the fixed weight coefficient explicit.
  calc
    dfpSqrtWeightedMatrixNorm G E = ‖(S⁻¹ * E) * S⁻¹‖ := by
      simp [dfpSqrtWeightedMatrixNorm, S, Matrix.mul_assoc]
    _ ≤ ‖S⁻¹ * E‖ * ‖S⁻¹‖ := norm_mul_le _ _
    _ ≤ (‖S⁻¹‖ * ‖E‖) * ‖S⁻¹‖ := by
          gcongr
          exact norm_mul_le _ _
    _ = ‖(CFC.sqrt G)⁻¹‖ ^ (2 : ℕ) * ‖E‖ := by
          simp [S]
          ring

/-- Helper for Chapter05 Theorem 5.4.15: for a positive-definite frozen Hessian, the ambient
matrix operator norm is controlled by the square-root-weighted DFP defect norm. -/
theorem norm_le_mul_dfpSqrtWeightedMatrixNorm
    {G E : MatrixN} (hG : G.PosDef) :
    ‖E‖ ≤ ‖CFC.sqrt G‖ ^ (2 : ℕ) * dfpSqrtWeightedMatrixNorm G E := by
  let S : MatrixN := CFC.sqrt G
  have hSunit : IsUnit S := by
    -- Positive definiteness makes the fixed square root invertible.
    simpa [S] using
      (CFC.isUnit_sqrt_iff G hG.posSemidef.nonneg).2 hG.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hRewrite : E = S * (S⁻¹ * E * S⁻¹) * S := by
    -- Insert the two inverse pairs once so the norm comparison stays in one spelling world.
    calc
      E = (1 : MatrixN) * E * (1 : MatrixN) := by simp
      _ = (S * S⁻¹) * E * (S⁻¹ * S) := by
            rw [Matrix.mul_nonsing_inv S hSdet, Matrix.nonsing_inv_mul S hSdet]
      _ = S * (S⁻¹ * E * S⁻¹) * S := by
            simp [Matrix.mul_assoc]
  -- Expand the conjugated spelling of `E` and use submultiplicativity twice.
  calc
    ‖E‖ = ‖S * (S⁻¹ * E * S⁻¹) * S‖ := by
          -- Rewrite only the left-hand `E` into the conjugated normal form.
          conv_lhs => rw [hRewrite]
    _ ≤ ‖S * (S⁻¹ * E * S⁻¹)‖ * ‖S‖ := by
          simpa [Matrix.mul_assoc] using norm_mul_le (S * (S⁻¹ * E * S⁻¹)) S
    _ ≤ (‖S‖ * ‖S⁻¹ * E * S⁻¹‖) * ‖S‖ := by
          gcongr
          exact norm_mul_le _ _
    _ = ‖CFC.sqrt G‖ ^ (2 : ℕ) * dfpSqrtWeightedMatrixNorm G E := by
          simp [dfpSqrtWeightedMatrixNorm, S]
          ring

/-- Helper for Chapter05 Theorem 5.4.15: the Jacobian-side stopping-aware update freezes the
current operator once the exact gradient vanishes, and otherwise applies the source DFP Hessian
update on the matrix side. -/
def dfpStoppingUpdateFunction
    (f : Point → ℝ) :
    JacobianUpdateFunction Point :=
  fun x B ↦
    if hgrad : gradient f x = 0 then
      {Bnext | Bnext = B}
    else
      {Bnext |
        Bnext =
          matrixToOperator
            (dfpHessianUpdate
              (operatorToMatrix B)
              (quasiNewtonNextIterate (gradient f) x B - x)
              (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))}

/-- Helper for Chapter05 Theorem 5.4.15: on the stationary branch, membership in the
stopping-aware update rule is exactly the frozen-matrix equality `Bₖ₊₁ = Bₖ`. -/
theorem mem_dfpStoppingUpdateFunction_of_gradient_eq_zero
    {f : Point → ℝ} {x : Point} {B Bnext : Operator}
    (hgrad : gradient f x = 0) :
    Bnext ∈ dfpStoppingUpdateFunction f x B ↔ Bnext = B := by
  -- Once the recorded gradient is zero, the singleton update collapses to `{B}`.
  simp [dfpStoppingUpdateFunction, hgrad]

/-- Helper for Chapter05 Theorem 5.4.15: on the active branch, membership in the
stopping-aware update rule is exactly the transported DFP Hessian update. -/
theorem mem_dfpStoppingUpdateFunction_of_gradient_ne_zero
    {f : Point → ℝ} {x : Point} {B Bnext : Operator}
    (hgrad : gradient f x ≠ 0) :
    Bnext ∈ dfpStoppingUpdateFunction f x B ↔
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)) := by
  -- The active branch keeps the singleton update on the explicit DFP matrix formula.
  simp [dfpStoppingUpdateFunction, hgrad]

/-- Helper for Chapter05 Theorem 5.4.15: two Hessian-side DFP runs with the same initial iterate
and initial Hessian approximation agree stagewise. -/
theorem dfpRun_eq_of_sameInitialData
    {D : Set Point} {f : Point → ℝ}
    {A1 A2 : DFPHessianRun D f}
    (hx0 : A1.x0 = A2.x0)
    (hB0 : A1.B0 = A2.B0) :
    ∀ k : ℕ, A1 k = A2 k ∧ A1.B k = A2.B k := by
  intro k
  induction k with
  | zero =>
      -- The initial data determine the zeroth iterate and Hessian approximation outright.
      exact ⟨hx0, by simpa using hB0⟩
  | succ k hk =>
      rcases hk with ⟨hxk, hBk⟩
      have hgk : A1.g k = A2.g k := by
        -- At the same iterate, the recorded gradients coincide by uniqueness of gradients.
        have hGrad2 : HasGradientAt f (A2.g k) (A1 k) := by
          simpa [hxk] using A2.hasGradientAt k
        exact (A1.hasGradientAt k).unique hGrad2
      have hxsucc : A1 (k + 1) = A2 (k + 1) := by
        -- The full DFP step is deterministic once the current iterate, matrix, and gradient agree.
        calc
          A1 (k + 1)
              = A1 k - Matrix.toEuclideanLin ((A1.B k)⁻¹) (A1.g k) := A1.step_eq k
          _ = A2 k - Matrix.toEuclideanLin ((A2.B k)⁻¹) (A2.g k) := by
                rw [hxk, hBk, hgk]
          _ = A2 (k + 1) := (A2.step_eq k).symm
      have hgsucc : A1.g (k + 1) = A2.g (k + 1) := by
        -- The next gradients are again forced by the common next iterate.
        have hGrad2 : HasGradientAt f (A2.g (k + 1)) (A1 (k + 1)) := by
          simpa [hxsucc] using A2.hasGradientAt (k + 1)
        exact (A1.hasGradientAt (k + 1)).unique hGrad2
      have hBsucc : A1.B (k + 1) = A2.B (k + 1) := by
        -- The Hessian-side DFP update is also deterministic on the realized secant data.
        calc
          A1.B (k + 1)
              = dfpHessianUpdate
                  (A1.B k) (A1.x (k + 1) - A1.x k) (A1.g (k + 1) - A1.g k) := A1.dfp_update k
          _ = dfpHessianUpdate
                (A2.B k) (A2.x (k + 1) - A2.x k) (A2.g (k + 1) - A2.g k) := by
                rw [hBk, hxsucc, hxk, hgsucc, hgk]
          _ = A2.B (k + 1) := (A2.dfp_update k).symm
      exact ⟨hxsucc, hBsucc⟩

/-- Helper for Chapter05 Theorem 5.4.15: once one Hessian-side DFP run with fixed initial data
is known to converge linearly, every DFP run with the same initial data has the same linear
convergence bound. -/
theorem dfpRun_linearlyConvergesTo_of_sameInitialData
    {D : Set Point} {f : Point → ℝ} {xStar : Point}
    {A1 A2 : DFPHessianRun D f}
    (hA1 : LinearlyConvergesTo A1 xStar)
    (hx0 : A1.x0 = A2.x0)
    (hB0 : A1.B0 = A2.B0) :
    LinearlyConvergesTo A2 xStar := by
  rcases hA1 with ⟨C, q, hC, hq, hbound⟩
  refine ⟨C, q, hC, hq, ?_⟩
  intro k
  have hxk : A1 k = A2 k := (dfpRun_eq_of_sameInitialData hx0 hB0 k).1
  -- Transfer the geometric error bound along the stagewise equality of the two runs.
  simpa [hxk] using hbound k

/-- Helper for Chapter05 Theorem 5.4.15: a Hessian-side DFP run never records a zero gradient,
because that would force a zero step and contradict the strict secant-curvature field. -/
theorem DFPHessianRun.gradient_ne_zero
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.g k ≠ 0 := by
  intro hg
  have hstep : A.x (k + 1) = A.x k := by
    -- A zero recorded gradient collapses the full DFP step to the identity.
    simpa [hg] using A.step_eq k
  have hcurv : 0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) :=
    A.secant_curvature_pos k
  -- Route correction: the contradiction is local to this one stage, so no tail argument is needed.
  simpa [hstep] using hcurv

/-- Helper for Chapter05 Theorem 5.4.15: every nonstopping Hessian-side DFP run induces the
stopping-aware owner by using the vacuous stationary branch. -/
def DFPHessianRun.toDFPHessianIteration
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianRun D f) :
    DFPHessianIteration D f :=
  { x0 := A.x0
    B0 := A.B0
    x := A.x
    B := A.B
    g := A.g
    x_zero := rfl
    B_zero := A.B_zero
    iterates_mem := A.iterates_mem
    hasGradientAt := A.hasGradientAt
    matrices_posDef := A.matrices_posDef
    stationaryContinuation := fun k hg ↦ by
      -- A genuine DFP run never reaches the stopping branch.
      exact False.elim ((A.gradient_ne_zero k) hg)
    step_eq := fun k _ ↦ by
      -- The active-step equation is inherited verbatim from the run.
      exact A.step_eq k
    secant_curvature_pos := fun k _ ↦ by
      -- The run already stores the strict secant-curvature field at every stage.
      exact A.secant_curvature_pos k
    dfp_update := fun k _ ↦ by
      -- The Hessian update is likewise unchanged on the active branch.
      exact A.dfp_update k }

/-- Helper for Chapter05 Theorem 5.4.15: sufficiently small operator-norm perturbations of the
frozen gradient derivative remain invertible. -/
theorem dfpOperator_isInvertible_nearReference
    {D : Set Point} {f : Point → ℝ}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D (gradient f)) :
    ∃ ρ > 0, ∀ ⦃B : Point →L[ℝ] Point⦄,
      ‖B - fderiv ℝ (gradient f) hF.xStar‖ < ρ → B.IsInvertible := by
  let DFstar : Point →L[ℝ] Point := fderiv ℝ (gradient f) hF.xStar
  have hRange :
      Set.range (fun e : Point ≃L[ℝ] Point ↦ (e : Point →L[ℝ] Point)) ∈ nhds DFstar := by
    -- Rewrite the frozen derivative as a continuous linear equivalence and use its standard
    -- neighborhood inside the ambient operator space.
    rcases hF.fderiv_isInvertible with ⟨e, he⟩
    simpa [DFstar, he] using e.nhds
  rcases Metric.mem_nhds_iff.mp hRange with ⟨ρ, hρ_pos, hρsub⟩
  refine ⟨ρ, hρ_pos, ?_⟩
  intro B hB
  have hBall : B ∈ Metric.ball DFstar ρ := by
    simpa [Metric.mem_ball, dist_eq_norm, DFstar] using hB
  rcases hρsub hBall with ⟨e, he⟩
  -- Membership in the nearby equivalence range witnesses invertibility.
  have heInv : (e : Point →L[ℝ] Point).IsInvertible := ContinuousLinearMap.isInvertible_equiv
  simpa [he] using heInv

/-- Helper for Chapter05 Theorem 5.4.15: the Assumption 5.4.2 owner restricts to the generic
local Jacobian-convergence assumptions for `gradient f` on the distinguished ball
`Metric.ball h.xStar h.ε`. -/
abbrev dfpGradientLocalConvergenceAssumptions
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) := by
  -- The strong-local-minimizer owner already contains the zero-gradient bridge required by the
  -- generic Jacobian local-convergence package.
  exact
    h.toHasScaledQuasiNewtonLocalAssumptions.toHasQuasiNewtonLocalConvergenceAssumptions
      h.gradient_eq_zero

/-- Helper for Chapter05 Theorem 5.4.15: the stopping-aware Jacobian admissibility domain keeps
the iterate inside a local ball and the Jacobian approximation inside a fixed operator-norm tube
around `fderiv ℝ (gradient f) xStar`. -/
def dfpStoppingLyapunovDom
    (xStar : Point) (DFstar : Operator) (ρ δ : ℝ) :
    Set (Point × Operator) :=
  {p | p.1 ∈ Metric.ball xStar ρ ∧ ‖p.2 - DFstar‖ ≤ δ}

/-- Helper for Chapter05 Theorem 5.4.15: a point/Jacobian pair with small point error and small
operator error belongs to the stopping-aware admissibility domain. -/
theorem mem_dfpStoppingLyapunovDom_of_smallErrors
    {xStar x : Point} {DFstar B : Operator} {ρ δ : ℝ}
    (hx : ‖x - xStar‖ < ρ)
    (hB : ‖B - DFstar‖ < δ) :
    (x, B) ∈ dfpStoppingLyapunovDom xStar DFstar ρ δ := by
  -- The domain is just the conjunction of the local-ball and operator-tube conditions.
  refine ⟨?_, hB.le⟩
  simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hx

/-- Helper for Chapter05 Theorem 5.4.15: the local Jacobian owner supplies an operator-norm tube
around `fderiv ℝ (gradient f) h.xStar` on which all transported Jacobian seeds are invertible. -/
theorem dfpStoppingInvertibleSeedRadius
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    ∃ ρ > 0, ∀ ⦃B : Operator⦄,
      ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρ → B.IsInvertible := by
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    dfpGradientLocalConvergenceAssumptions h
  have hLocal_xStar : hLocal.xStar = h.xStar := rfl
  -- Reuse the generic invertible-neighborhood theorem after moving to the local ball owner.
  simpa [hLocal, hLocal_xStar] using
    dfpOperator_isInvertible_nearReference (hF := hLocal)

/-- Helper for Chapter05 Theorem 5.4.15: sufficiently small DFP matrix-norm error places the
initial Jacobian seed inside the stopping-aware admissibility domain and makes the transported
seed invertible. -/
theorem dfpStoppingLyapunovDom_initialSeed
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρx ρB : ℝ}
    (hρB_pos : 0 < ρB)
    (hInvNear : ∀ ⦃B : Operator⦄,
      ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρB → B.IsInvertible) :
    ∃ δ > 0, ∀ ⦃x0 : Point⦄ ⦃B0 : MatrixN⦄,
      ‖x0 - h.xStar‖ < ρx →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      (x0, matrixToOperator B0) ∈
          dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρx ρB ∧
        (matrixToOperator B0).IsInvertible := by
  rcases dfpInitialOperatorError_of_matrixNormSmall h hρB_pos with ⟨δ, hδ, hδclose⟩
  refine ⟨δ, hδ, ?_⟩
  intro x0 B0 hx0 hB0
  have hBclose :
      ‖matrixToOperator B0 - fderiv ℝ (gradient f) h.xStar‖ < ρB :=
    hδclose hB0
  refine
    ⟨mem_dfpStoppingLyapunovDom_of_smallErrors hx0 hBclose, hInvNear hBclose⟩

/-- Helper for Theorem 5 4 15: a weighted matrix-defect bound transports in one step to the
operator-tube Lyapunov domain used by the stopping-aware Jacobian iteration. -/
private theorem dfpStoppingWeightedTube_toLyapunovDom
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {x : Point} {B : Operator} {ρ M δDom : ℝ}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hW :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix B - dfpReferenceHessian h) ≤
        M)
    (hTube : ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * M ≤ δDom) :
    (x, B) ∈
      dfpStoppingLyapunovDom
        h.xStar
        (fderiv ℝ (gradient f) h.xStar)
        ρ
        δDom := by
  have hRefPos : (dfpReferenceHessian h).PosDef := by
    -- The frozen Hessian at `x*` is positive definite, so the weighted-to-ambient norm bridge
    -- applies to the transported Jacobian defect.
    simpa [dfpReferenceHessian] using h.xStar_hessian_posDef
  have hOp :
      ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤ δDom := by
    -- First convert the operator defect to the matrix spelling, then bound the ambient norm by
    -- the weighted defect and spend the chosen tube budget.
    rw [← operatorToMatrix_dfpReferenceError_norm_eq (h := h) B]
    exact (norm_le_mul_dfpSqrtWeightedMatrixNorm hRefPos).trans <| by
      exact mul_le_mul_of_nonneg_left hW (by positivity) |>.trans hTube
  -- The Lyapunov domain is exactly the point ball together with the operator tube bound.
  exact ⟨hx, hOp⟩

/-- Helper for Theorem 5 4 15: sufficiently small initial DFP matrix error yields the weighted
matrix-defect bound needed by the weighted-first stopping-aware route. -/
private theorem dfpInitialWeightedError_of_matrixNormSmall
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {δOp : ℝ}
    (hδOp_pos : 0 < δOp) :
    ∃ δ > 0, ∀ ⦃B0 : MatrixN⦄,
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
        dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (B0 - dfpReferenceHessian h) ≤
          ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * δOp := by
  rcases dfpInitialOperatorError_of_matrixNormSmall h hδOp_pos with ⟨δ, hδ_pos, hδ_to_op⟩
  refine ⟨δ, hδ_pos, ?_⟩
  intro B0 hB0
  have hOp :
      ‖matrixToOperator B0 - fderiv ℝ (gradient f) h.xStar‖ < δOp :=
    hδ_to_op hB0
  have hMat :
      ‖B0 - dfpReferenceHessian h‖ < δOp := by
    -- Rewrite the initial operator error back to the canonical matrix spelling once.
    have hMatOp :
        ‖operatorToMatrix (matrixToOperator B0) - dfpReferenceHessian h‖ < δOp := by
      rw [operatorToMatrix_dfpReferenceError_norm_eq (h := h) (B := matrixToOperator B0)]
      exact hOp
    simpa [operatorToMatrix_matrixToOperator] using hMatOp
  -- The weighted defect is controlled by the ambient matrix norm with the fixed inverse-sqrt
  -- coefficient.
  exact
    (dfpSqrtWeightedMatrixNorm_le_mul_norm
      (G := dfpReferenceHessian h)
      (E := B0 - dfpReferenceHessian h)).trans <| by
      gcongr

/-- Helper for Chapter05 Theorem 5.4.15: a Hessian-side DFP run cannot start exactly at the
stationary point `h.xStar`, because the first DFP step is then zero and the strict secant
curvature field collapses. -/
theorem no_dfpRun_from_stationary_start
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {A : DFPHessianRun D f}
    (hx0 : A.x0 = h.xStar) :
    False := by
  -- The stationary start forces the recorded initial gradient to be the true zero gradient.
  have hg0 : A.g 0 = 0 := by
    simpa [DFPHessianRun.x0, hx0, h.gradient_eq_zero] using
      (A.hasGradientAt 0).gradient.symm
  have hx1 : A 1 = h.xStar := by
    -- With zero gradient, the first quasi-Newton step is definitionally stationary.
    simpa [DFPHessianRun.x0, hx0, hg0] using A.step_eq 0
  have hg1 : A.g 1 = 0 := by
    -- The next iterate is still `h.xStar`, so its recorded gradient is zero again.
    simpa [hx1, h.gradient_eq_zero] using
      (A.hasGradientAt 1).gradient.symm
  have hcurv : 0 < dotProduct (A 1 - A 0) (A.g 1 - A.g 0) := A.secant_curvature_pos 0
  -- Route correction: the contradiction is local to the first stage, so there is no need to
  -- inspect any later part of the run.
  simp at hcurv
  simpa [DFPHessianRun.x0, hx0, hx1, hg0, hg1] using hcurv

/-- Helper for Chapter05 Theorem 5.4.15: if a stopping-aware DFP iteration starts at `h.xStar`,
then every stage remains frozen at `h.xStar`, the seed matrix stays equal to `B₀`, and every
recorded gradient is zero. -/
theorem dfpIteration_stationaryData_of_x0_eq_xStar
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (hx0 : A.x0 = h.xStar) :
    ∀ k : ℕ, A k = h.xStar ∧ A.B k = A.B0 ∧ A.g k = 0 := by
  have hGradStar : HasGradientAt f 0 h.xStar := by
    -- The stationary point has the canonical zero gradient.
    simpa [h.gradient_eq_zero] using
      (h.differentiableAt_xStar.hasGradientAt : HasGradientAt f (gradient f h.xStar) h.xStar)
  intro k
  induction k with
  | zero =>
      -- At stage `0`, the data are exactly the prescribed initial data.
      have hA0 : HasGradientAt f (A.g 0) h.xStar := by
        simpa [hx0, A.x_zero] using A.hasGradientAt 0
      exact ⟨by simpa [hx0] using A.x_zero, by simpa using A.B_zero, hA0.unique hGradStar⟩
  | succ k hk =>
      rcases hk with ⟨hxk, hBk, hgk⟩
      have hFrozen : A.x (k + 1) = A.x k ∧ A.B (k + 1) = A.B k :=
        A.stationaryContinuation k hgk
      have hGradNext : HasGradientAt f (A.g (k + 1)) h.xStar := by
        -- The frozen iterate is again `h.xStar`, so the recorded gradient must stay zero.
        simpa [hFrozen.1, hxk] using A.hasGradientAt (k + 1)
      exact
        ⟨by simpa [hxk] using hFrozen.1,
          by simpa [hBk] using hFrozen.2,
          hGradNext.unique hGradStar⟩

/-- Helper for Chapter05 Theorem 5.4.15: any stopping-aware DFP iteration started at `h.xStar`
is the constant sequence at `h.xStar`, hence it converges linearly with the trivial zero-error
bound. -/
theorem dfpIteration_linearlyConvergesTo_of_x0_eq_xStar
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianIteration D f)
    (hx0 : A.x0 = h.xStar) :
    LinearlyConvergesTo A h.xStar := by
  -- The stagewise stationary-data lemma turns every error norm into `0`.
  refine ⟨0, 1 / 2, le_rfl, by norm_num, ?_⟩
  intro k
  have hxk : A k = h.xStar := (dfpIteration_stationaryData_of_x0_eq_xStar h A hx0 k).1
  simp [hxk]

/-- Helper for Chapter05 Theorem 5.4.15: the exact stationary seed `x₀ = h.xStar` already
produces the small-start owner by the constant stopping-aware DFP iteration. -/
theorem dfpSmallStartConvergence_of_x0_eq_xStar
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (B0 : MatrixN)
    (hB0 : B0.PosDef) :
    DFPSmallStartConvergence D f h.xStar h.xStar B0 := by
  refine
    { exists_run := ?_
      linear := ?_ }
  · -- Build the constant stationary DFP iteration witnessing existence.
    refine
      ⟨({ x0 := h.xStar
          B0 := B0
          x := fun _ ↦ h.xStar
          B := fun _ ↦ B0
          g := fun _ ↦ 0
          x_zero := rfl
          B_zero := rfl
          iterates_mem := fun _ ↦ h.xStar_mem
          hasGradientAt := ?_
          matrices_posDef := fun _ ↦ hB0
          stationaryContinuation := ?_
          step_eq := ?_
          secant_curvature_pos := ?_
          dfp_update := ?_ } : DFPHessianIteration D f), ?_⟩
    · -- Every stage records the zero gradient at the stationary point.
      intro k
      simpa [h.gradient_eq_zero] using
        (h.differentiableAt_xStar.hasGradientAt : HasGradientAt f (gradient f h.xStar) h.xStar)
    · -- Once the recorded gradient is zero, the stopping-aware owner freezes immediately.
      intro k hg
      exact ⟨rfl, rfl⟩
    · -- The active-step field is vacuous because the stored gradient is identically zero.
      intro k hg
      exfalso
      exact hg rfl
    · -- Positive secant curvature is likewise vacuous on the stationary branch.
      intro k hg
      exfalso
      exact hg rfl
    · -- No DFP update is executed once the stopping criterion has fired.
      intro k hg
      exfalso
      exact hg rfl
    · constructor
      · rfl
      constructor
      · rfl
      · -- The witness run is already constant at `h.xStar`.
        exact dfpIteration_linearlyConvergesTo_of_x0_eq_xStar h _ rfl
  · -- Any other stopping-aware DFP iteration with the same stationary seed has the same tail.
    intro A hx0 _
    exact dfpIteration_linearlyConvergesTo_of_x0_eq_xStar h A hx0

/-- Helper for Chapter05 Theorem 5.4.15: two stopping-aware Hessian-side DFP iterations with the
same initial iterate and seed matrix agree stagewise, including their recorded gradients. -/
theorem dfpIteration_eq_of_sameInitialData
    {D : Set Point} {f : Point → ℝ}
    {A1 A2 : DFPHessianIteration D f}
    (hx0 : A1.x0 = A2.x0)
    (hB0 : A1.B0 = A2.B0) :
    ∀ k : ℕ, A1 k = A2 k ∧ A1.B k = A2.B k ∧ A1.g k = A2.g k := by
  intro k
  induction k with
  | zero =>
      -- The prescribed initial data already determine stage `0`.
      exact ⟨by simpa [A1.x_zero, A2.x_zero] using hx0,
        by simpa using hB0,
        by
          have hGrad2 : HasGradientAt f (A2.g 0) (A1 0) := by
            simpa [A1.x_zero, A2.x_zero, hx0] using A2.hasGradientAt 0
          exact (A1.hasGradientAt 0).unique hGrad2⟩
  | succ k hk =>
      rcases hk with ⟨hxk, hBk, hgk⟩
      by_cases hzero : A1.g k = 0
      · have hzero2 : A2.g k = 0 := by
          simpa [hgk] using hzero
        have hFrozen1 : A1.x (k + 1) = A1.x k ∧ A1.B (k + 1) = A1.B k :=
          A1.stationaryContinuation k hzero
        have hFrozen2 : A2.x (k + 1) = A2.x k ∧ A2.B (k + 1) = A2.B k :=
          A2.stationaryContinuation k hzero2
        have hxsucc : A1 (k + 1) = A2 (k + 1) := by
          -- Once both iterations have reached the stationary branch, the next state is frozen.
          calc
            A1 (k + 1) = A1 k := hFrozen1.1
            _ = A2 k := hxk
            _ = A2 (k + 1) := hFrozen2.1.symm
        have hBsucc : A1.B (k + 1) = A2.B (k + 1) := by
          -- The seed matrix is frozen along the stationary continuation as well.
          calc
            A1.B (k + 1) = A1.B k := hFrozen1.2
            _ = A2.B k := hBk
            _ = A2.B (k + 1) := hFrozen2.2.symm
        have hgsucc : A1.g (k + 1) = A2.g (k + 1) := by
          -- The common next iterate forces the recorded gradients to coincide by uniqueness.
          have hGrad2 : HasGradientAt f (A2.g (k + 1)) (A1 (k + 1)) := by
            simpa [hxsucc] using A2.hasGradientAt (k + 1)
          exact (A1.hasGradientAt (k + 1)).unique hGrad2
        exact ⟨hxsucc, hBsucc, hgsucc⟩
      · have hzero2 : A2.g k ≠ 0 := by
          simpa [hgk] using hzero
        have hxsucc : A1 (k + 1) = A2 (k + 1) := by
          -- On the active branch, the DFP step is deterministic from the current data.
          calc
            A1 (k + 1)
                = A1 k - Matrix.toEuclideanLin ((A1.B k)⁻¹) (A1.g k) := A1.step_eq k hzero
            _ = A2 k - Matrix.toEuclideanLin ((A2.B k)⁻¹) (A2.g k) := by
                  rw [hxk, hBk, hgk]
            _ = A2 (k + 1) := (A2.step_eq k hzero2).symm
        have hgsucc : A1.g (k + 1) = A2.g (k + 1) := by
          -- The common active-step endpoint again fixes the recorded next gradient.
          have hGrad2 : HasGradientAt f (A2.g (k + 1)) (A1 (k + 1)) := by
            simpa [hxsucc] using A2.hasGradientAt (k + 1)
          exact (A1.hasGradientAt (k + 1)).unique hGrad2
        have hBsucc : A1.B (k + 1) = A2.B (k + 1) := by
          -- The active DFP update is likewise determined by the realized secant pair.
          calc
            A1.B (k + 1)
                = dfpHessianUpdate
                    (A1.B k) (A1.x (k + 1) - A1.x k) (A1.g (k + 1) - A1.g k) :=
                  A1.dfp_update k hzero
            _ = dfpHessianUpdate
                  (A2.B k) (A2.x (k + 1) - A2.x k) (A2.g (k + 1) - A2.g k) := by
                  rw [hBk, hxsucc, hxk, hgsucc, hgk]
            _ = A2.B (k + 1) := (A2.dfp_update k hzero2).symm
        exact ⟨hxsucc, hBsucc, hgsucc⟩

/-- Helper for Chapter05 Theorem 5.4.15: linear convergence of one stopping-aware DFP iteration
propagates to every iteration with the same initial data. -/
theorem dfpIteration_linearlyConvergesTo_of_sameInitialData
    {D : Set Point} {f : Point → ℝ} {xStar : Point}
    {A1 A2 : DFPHessianIteration D f}
    (hA1 : LinearlyConvergesTo A1 xStar)
    (hx0 : A1.x0 = A2.x0)
    (hB0 : A1.B0 = A2.B0) :
    LinearlyConvergesTo A2 xStar := by
  rcases hA1 with ⟨C, q, hC, hq, hbound⟩
  refine ⟨C, q, hC, hq, ?_⟩
  intro k
  have hxk : A1 k = A2 k := (dfpIteration_eq_of_sameInitialData hx0 hB0 k).1
  -- The geometric error bound transfers along the stagewise equality of the two iterations.
  simpa [hxk] using hbound k

/-- Helper for Chapter05 Theorem 5.4.15: once one stopping-aware DFP iteration with initial data
`x₀`, `B₀` is known to converge linearly, the small-start owner follows immediately. -/
theorem dfpSmallStartConvergence_of_exists_linearlyConvergentIteration
    {D : Set Point} {f : Point → ℝ} {xStar x0 : Point} {B0 : MatrixN}
    (hexists :
      ∃ A : DFPHessianIteration D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A xStar) :
    DFPSmallStartConvergence D f xStar x0 B0 := by
  rcases hexists with ⟨A, hx0, hB0, hlinear⟩
  refine
    { exists_run := ⟨A, hx0, hB0, hlinear⟩
      linear := ?_ }
  intro A' hx0' hB0'
  -- Same-start uniqueness reduces the universal linearity clause to the witness iteration.
  exact
    dfpIteration_linearlyConvergesTo_of_sameInitialData
      hlinear
      (hx0.trans hx0'.symm)
      (hB0.trans hB0'.symm)

/-- Helper for Chapter05 Theorem 5.4.15: one linearly convergent Hessian-side DFP run already
produces the stopping-aware small-start owner, because the run can be viewed as a DFP iteration
whose stationary branch is vacuous. -/
theorem dfpSmallStartConvergence_of_exists_linearlyConvergentRun
    {D : Set Point} {f : Point → ℝ} {xStar x0 : Point} {B0 : MatrixN}
    (hexists :
      ∃ A : DFPHessianRun D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A xStar) :
    DFPSmallStartConvergence D f xStar x0 B0 := by
  rcases hexists with ⟨A, hx0, hB0, hlinear⟩
  -- Route correction: the stopping-aware owner does not need a separate moving-branch witness
  -- once a full DFP run is already available.
  refine
    dfpSmallStartConvergence_of_exists_linearlyConvergentIteration
      ⟨A.toDFPHessianIteration, ?_, ?_, ?_⟩
  · simpa [DFPHessianRun.toDFPHessianIteration] using hx0
  · simpa [DFPHessianRun.toDFPHessianIteration] using hB0
  · simpa [DFPHessianRun.toDFPHessianIteration] using hlinear

/-- Helper for Chapter05 Theorem 5.4.15: on the stationary branch of the stopping-aware
Jacobian update, the next iterate and the next operator are both frozen. -/
theorem jacobianStopping_stationary_eq
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hgrad : gradient f (AJ.x k) = 0) :
    AJ.x (k + 1) = AJ.x k ∧ AJ.B (k + 1) = AJ.B k := by
  have hx :
      AJ.x (k + 1) = AJ.x k := by
    -- The generic Jacobian step becomes stationary once the current gradient vanishes.
    calc
      AJ.x (k + 1) = quasiNewtonNextIterate (gradient f) (AJ.x k) (AJ.B k) := AJ.step_eq k
      _ = AJ.x k := by
            simp [quasiNewtonNextIterate, hgrad]
  have hB :
      AJ.B (k + 1) = AJ.B k := by
    -- The singleton stopping rule records exactly the frozen operator on the stationary branch.
    exact
      (mem_dfpStoppingUpdateFunction_of_gradient_eq_zero
        (f := f) (x := AJ.x k) (B := AJ.B k) (Bnext := AJ.B (k + 1)) hgrad).1 (AJ.update_mem k)
  exact ⟨hx, hB⟩

/-- Helper for Chapter05 Theorem 5.4.15: on the active branch of the stopping-aware Jacobian
update, the transported next operator is exactly the DFP Hessian update on the matrix side. -/
theorem jacobianStopping_dfpUpdate_eq
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hgrad : gradient f (AJ.x k) ≠ 0) :
    operatorToMatrix (AJ.B (k + 1)) =
      dfpHessianUpdate
        (operatorToMatrix (AJ.B k))
        (AJ.x (k + 1) - AJ.x k)
        (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)) := by
  have hUpdate :
      AJ.B (k + 1) =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix (AJ.B k))
            (quasiNewtonNextIterate (gradient f) (AJ.x k) (AJ.B k) - AJ.x k)
            (gradient f (quasiNewtonNextIterate (gradient f) (AJ.x k) (AJ.B k)) -
              gradient f (AJ.x k))) := by
    -- The active branch of the set-valued update is the explicit DFP singleton.
    exact
      (mem_dfpStoppingUpdateFunction_of_gradient_ne_zero
        (f := f) (x := AJ.x k) (B := AJ.B k) (Bnext := AJ.B (k + 1)) hgrad).1 (AJ.update_mem k)
  -- Rewrite the explicit singleton update through the realized Jacobian step once.
  simpa [AJ.step_eq k] using congrArg operatorToMatrix hUpdate

/-- Helper for Chapter05 Theorem 5.4.15: if the current transported Jacobian matrix is
positive definite, then the active stopping-aware Jacobian step is exactly the Hessian-side DFP
step with that matrix inverse. -/
theorem jacobianStopping_activeStep_eq
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hPos : (operatorToMatrix (AJ.B k)).PosDef)
    (hgrad : gradient f (AJ.x k) ≠ 0) :
    AJ.x (k + 1) =
      AJ.x k -
        Matrix.toEuclideanLin ((operatorToMatrix (AJ.B k))⁻¹) (gradient f (AJ.x k)) := by
  have hInv :
      (AJ.B k).inverse = matrixToOperator ((operatorToMatrix (AJ.B k))⁻¹) := by
    -- Rewrite the operator inverse through the matrix transport only after positive
    -- definiteness makes the matrix inverse canonical.
    calc
      (AJ.B k).inverse = matrixToOperator (operatorToMatrix ((AJ.B k).inverse)) := by
        simp
      _ = matrixToOperator ((operatorToMatrix (AJ.B k))⁻¹) := by
        rw [show operatorToMatrix ((AJ.B k).inverse) = (operatorToMatrix (AJ.B k))⁻¹ by
          simpa using
            operatorToMatrix_matrixToOperator_inverse_eq_inv
              (H := operatorToMatrix (AJ.B k)) hPos]
  -- Replace the operator inverse by its matrix-side spelling and stay on the Hessian surface.
  calc
    AJ.x (k + 1) = quasiNewtonNextIterate (gradient f) (AJ.x k) (AJ.B k) := AJ.step_eq k
    _ = AJ.x k - Matrix.toEuclideanLin ((operatorToMatrix (AJ.B k))⁻¹) (gradient f (AJ.x k)) := by
          simp [quasiNewtonNextIterate, hInv, matrixToOperator_apply]

/-- Helper for Chapter05 Theorem 5.4.15: on an active stopping-aware Jacobian stage,
invertibility of the current Jacobian approximation already forces the realized quasi-Newton
step to be nonzero. -/
theorem jacobianStopping_activeStep_ne_zero_of_invertible
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hgrad : gradient f (AJ.x k) ≠ 0) :
    AJ.x (k + 1) ≠ AJ.x k := by
  intro hstep
  have hStepEq :
      AJ.x (k + 1) - AJ.x k = -((AJ.B k).inverse (gradient f (AJ.x k))) := by
    -- Expand the active quasi-Newton step exactly once before isolating the inverse image.
    rw [AJ.step_eq k, quasiNewtonNextIterate]
    abel
  have hInvZero : (AJ.B k).inverse (gradient f (AJ.x k)) = 0 := by
    -- If the stage were stationary on the active branch, the inverse image of the gradient
    -- would vanish.
    have : 0 = -((AJ.B k).inverse (gradient f (AJ.x k))) := by
      simpa [hstep] using hStepEq
    simpa using this
  have hGradZero : gradient f (AJ.x k) = 0 := by
    -- Apply the current invertible Jacobian approximation to move the vanishing inverse image
    -- back to the gradient itself.
    simpa [(AJ.matrices_invertible k).self_apply_inverse] using congrArg (AJ.B k) hInvZero
  exact hgrad hGradZero

/-- Helper for Chapter05 Theorem 5.4.15: on an active stopping-aware Jacobian stage, positive
definiteness of the transported matrix forces the realized quasi-Newton step to be nonzero. -/
theorem jacobianStopping_activeStep_ne_zero
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hPos : (operatorToMatrix (AJ.B k)).PosDef)
    (hgrad : gradient f (AJ.x k) ≠ 0) :
    AJ.x (k + 1) ≠ AJ.x k := by
  -- Route correction: positive definiteness is stronger than needed here; the active-step
  -- contradiction only uses invertibility of the current Jacobian approximation.
  exact jacobianStopping_activeStep_ne_zero_of_invertible (AJ := AJ) k hgrad

/-- Helper for Chapter05 Theorem 5.4.15: if an active stopping-aware Jacobian stage and its next
iterate both stay inside a small ball where `gradient f` has positive secant curvature, then the
realized stage inherits that curvature directly. -/
theorem jacobianStopping_activeCurvature_pos_of_ball
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    {ρ : ℝ}
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    (k : ℕ)
    (hxk : AJ.x k ∈ Metric.ball h.xStar ρ)
    (hxnext : AJ.x (k + 1) ∈ Metric.ball h.xStar ρ)
    (hgrad : gradient f (AJ.x k) ≠ 0) :
    0 < dotProduct
      (AJ.x (k + 1) - AJ.x k)
      (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)) := by
  -- The small-ball curvature theorem applies once the active stage is known to move.
  exact
    hcurvBall
      (AJ.x k)
      (AJ.x (k + 1))
      hxk
      hxnext
      (jacobianStopping_activeStep_ne_zero_of_invertible (AJ := AJ) k hgrad)

/-- Helper for Chapter05 Theorem 5.4.15: positive definiteness of the current transported
Jacobian matrix and positivity of the realized secant curvature propagate across an active
stopping-aware Jacobian stage. -/
theorem jacobianStopping_activeStage_posDef
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (k : ℕ)
    (hPos : (operatorToMatrix (AJ.B k)).PosDef)
    (hgrad : gradient f (AJ.x k) ≠ 0)
    (hcurv :
      0 < dotProduct
        (AJ.x (k + 1) - AJ.x k)
        (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k))) :
    (operatorToMatrix (AJ.B (k + 1))).PosDef := by
  have hSymm : (operatorToMatrix (AJ.B k)).IsSymm := by
    -- Positive definiteness gives the symmetry spelling needed by the BFGS-to-DFP bridge.
    simpa [Matrix.isHermitian_iff_isSymm] using hPos.isHermitian
  rw [jacobianStopping_dfpUpdate_eq (AJ := AJ) k hgrad, jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate]
  have hBase :
      dfpInverseUpdate
          (operatorToMatrix (AJ.B k))
          (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k))
          (AJ.x (k + 1) - AJ.x k) =
        bfgsHessianUpdate
          (operatorToMatrix (AJ.B k))
          (AJ.x (k + 1) - AJ.x k)
          (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)) := by
    -- Swap the secant data once so the active-stage goal matches the inverse-side DFP owner.
    simpa [dfpInverseUpdate, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct_comm] using
      (bfgsHessianUpdate_eq_explicitBase
        (operatorToMatrix (AJ.B k))
        hSymm
        (AJ.x (k + 1) - AJ.x k)
        (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k))).symm
  rw [← hBase]
  -- After swapping the secant data once, the standard DFP inverse-update positivity lemma
  -- applies directly to the realized curvature pairing.
  simpa [dotProduct_comm] using
    dfpInverseUpdate_posDef_of_posDef_of_curvature_local
      (H := operatorToMatrix (AJ.B k))
      hPos
      (s := gradient f (AJ.x (k + 1)) - gradient f (AJ.x k))
      (y := AJ.x (k + 1) - AJ.x k)
      (by simpa [dotProduct_comm] using hcurv)

/-- Helper for Chapter05 Theorem 5.4.15: once a stopping-aware Jacobian iteration is known to
have positive-definite transported matrices and positive secant curvature on every active stage,
it transports directly to the source-facing stopping-aware DFP owner. -/
theorem jacobianStoppingToDfpIteration
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator} {xStar : Point}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0)
    (hB0 : (operatorToMatrix B0).PosDef)
    (hCurv :
      ∀ k : ℕ, gradient f (AJ.x k) ≠ 0 →
        0 < dotProduct
          (AJ.x (k + 1) - AJ.x k)
          (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)))
    (hLinear : LinearlyConvergesTo AJ.x xStar) :
    ∃ A : DFPHessianIteration D f,
      A.x0 = x0 ∧ A.B0 = operatorToMatrix B0 ∧ LinearlyConvergesTo A xStar := by
  have hPosAll : ∀ k : ℕ, (operatorToMatrix (AJ.B k)).PosDef := by
    intro k
    induction k with
    | zero =>
        -- The transported seed matrix is positive definite by hypothesis.
        simpa [AJ.B_zero] using hB0
    | succ k hk =>
        by_cases hgrad : gradient f (AJ.x k) = 0
        · have hFrozen := jacobianStopping_stationary_eq (AJ := AJ) k hgrad
          -- On the stationary branch, the matrix is frozen, so positivity persists unchanged.
          simpa [hFrozen.2] using hk
        · -- On the active branch, positivity propagates through the DFP update itself.
          exact
            jacobianStopping_activeStage_posDef
              (AJ := AJ) k hk hgrad (hCurv k hgrad)
  refine
    ⟨{ x0 := x0
       B0 := operatorToMatrix B0
       x := AJ.x
       B := fun k ↦ operatorToMatrix (AJ.B k)
       g := fun k ↦ gradient f (AJ.x k)
       x_zero := AJ.x_zero
       B_zero := by simpa using congrArg operatorToMatrix AJ.B_zero
       iterates_mem := AJ.iterates_mem
       hasGradientAt := ?_
       matrices_posDef := hPosAll
       stationaryContinuation := ?_
       step_eq := ?_
       secant_curvature_pos := ?_
       dfp_update := ?_ }, rfl, rfl, ?_⟩
  · intro k
    -- Every iterate still lies in the original open `C²` domain, so the true gradient is
    -- available as the recorded source-facing gradient field.
    exact
      ((h.contDiffOn.contDiffAt (h.open_domain.mem_nhds (AJ.iterates_mem k))).differentiableAt
        (by norm_num)).hasGradientAt
  · intro k hgrad
    -- The stationary stopping-aware DFP owner inherits the frozen Jacobian branch verbatim.
    rcases jacobianStopping_stationary_eq (AJ := AJ) k hgrad with ⟨hx, hB⟩
    exact ⟨hx, by simpa [hB] using congrArg operatorToMatrix hB⟩
  · intro k hgrad
    -- The active Jacobian step becomes the Hessian-side DFP step after one inverse transport.
    exact jacobianStopping_activeStep_eq (AJ := AJ) k (hPosAll k) hgrad
  · intro k hgrad
    -- The transported DFP owner uses the same realized curvature pairing on the active branch.
    exact hCurv k hgrad
  · intro k hgrad
    -- The active Jacobian update is already the explicit DFP matrix update after transport.
    exact jacobianStopping_dfpUpdate_eq (AJ := AJ) k hgrad
  · -- Linear convergence depends only on the iterate sequence, which is unchanged by transport.
    simpa using hLinear

/-- Helper for Chapter05 Theorem 5.4.15: on real Euclidean space, `dotProduct u v` is the inner
product `inner ℝ v u`. -/
lemma dotProduct_eq_inner_rev (u v : Point) :
    dotProduct u v = inner ℝ v u := by
  simpa using (EuclideanSpace.inner_eq_star_dotProduct v u).symm

/-- Helper for Chapter05 Theorem 5.4.15: shrink the one-third neighborhood witness to a
concrete ball that stays inside `Metric.ball h.xStar h.ε` and already controls the weighted
secant-error coefficient by `1 / 3`. -/
theorem chooseDfpStoppingRadius
    {D : Set Point} {f : Point → ℝ}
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
  rcases h_oneThird with ⟨ρ0, hρ0_pos, _⟩
  have hc0_nonneg : 0 ≤ c0 := by
    positivity
  have hc_pos : 0 < c := by
    -- The auxiliary coefficient `c = c0 + 1` is strictly positive by construction.
    dsimp [c]
    linarith
  let ρ : ℝ := min ρ0 (min h.ε ((3 * c)⁻¹))
  have hρ_pos : 0 < ρ := by
    have hcut_pos : 0 < (3 * c)⁻¹ := by
      exact inv_pos.mpr (by positivity)
    -- Keep the ball simultaneously inside the original witness ball, the source `ε`-ball, and
    -- the explicit scalar cutoff forcing the coefficient below `1 / 3`.
    dsimp [ρ]
    exact lt_min hρ0_pos (lt_min h.ε_pos hcut_pos)
  refine ⟨ρ, hρ_pos, ?_⟩
  constructor
  · -- The chosen radius stays within the source local ball.
    dsimp [ρ]
    exact (min_le_right ρ0 (min h.ε ((3 * c)⁻¹))).trans (min_le_left h.ε ((3 * c)⁻¹))
  · intro x xNext hx hxNext
    have hsigma_lt : dfpSigma x xNext h.xStar < ρ := by
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxNextNorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      -- Both local errors are below `ρ`, so the `max` error size is also below `ρ`.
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
      -- Bound the weighted coefficient by the explicit cutoff `c * ρ`.
      calc
        c0 * dfpSigma x xNext h.xStar ≤ c0 * ρ := by
              exact mul_le_mul_of_nonneg_left hσ_le_ρ hc0_nonneg
        _ ≤ c * ρ := by
              exact mul_le_mul_of_nonneg_right hc0_le_c hρ_nonneg
        _ ≤ (1 / 3 : ℝ) := hupper_cut
    constructor
    · exact mul_nonneg hc0_nonneg hσ_nonneg
    · simpa [c0] using hupper

/-- Helper for Chapter05 Theorem 5.4.15: on a sufficiently small ball around `h.xStar`, the
gradient map is strongly monotone, so every nontrivial secant pair has strictly positive
curvature. -/
theorem gradientSecantCurvature_pos_onSmallBall
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) :
    ∃ ρ > 0, ρ ≤ h.ε ∧
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x) := by
  have hC2nhds : ∃ s ∈ nhds h.xStar, ContDiffOn ℝ 2 f s := by
    -- The standing `C²` hypothesis on the open domain already gives the neighborhood witness
    -- required by the Chapter 3 local Hessian-band theorem.
    exact ⟨D, h.open_domain.mem_nhds h.xStar_mem, h.contDiffOn⟩
  have hPosDefQuad : ∀ y : Point, y ≠ 0 → 0 < hessianQuadraticAt f h.xStar y := by
    intro y hy
    have hyLp : y.ofLp ≠ 0 := by
      intro hyZero
      apply hy
      exact WithLp.ofLp_injective (p := 2) hyZero
    have hHessianEq :
        Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) =
          (hessianAt f h.xStar : Point →ₗ[ℝ] Point) := by
      rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
      exact congrArg (fun T : Operator ↦ (T : Point →ₗ[ℝ] Point))
        (toEuclideanCLM_quasiNewtonHessianMatrix f h.xStar)
    have hHessianApplyEq :
        Matrix.toEuclideanLin (quasiNewtonHessianMatrix f h.xStar) y =
          (hessianAt f h.xStar : Point →ₗ[ℝ] Point) y := by
      rw [hHessianEq]
    have hHessianApplyOfLp :
        ((hessianAt f h.xStar) y).ofLp =
          (quasiNewtonHessianMatrix f h.xStar).mulVec y.ofLp := by
      calc
        ((hessianAt f h.xStar) y).ofLp =
            ((matrixToOperator (quasiNewtonHessianMatrix f h.xStar)) y).ofLp := by
              simpa [matrixToOperator] using congrArg (fun T : Operator ↦ T y)
                (toEuclideanCLM_quasiNewtonHessianMatrix f h.xStar).symm
        _ = (quasiNewtonHessianMatrix f h.xStar).mulVec y.ofLp := by
              simpa [matrixToOperator_apply] using
                (Matrix.ofLp_toEuclideanLin_apply (quasiNewtonHessianMatrix f h.xStar) y)
    have hHessianPos :
        0 < dotProduct y ((hessianAt f h.xStar : Point →ₗ[ℝ] Point) y) := by
      simpa [dotProduct, hHessianApplyOfLp] using
        h.xStar_hessian_posDef.dotProduct_mulVec_pos hyLp
    have hQuadPos :
        0 < inner ℝ y ((hessianAt f h.xStar) y) := by
      -- First stay on the concrete matrix quadratic-form surface provided by positive
      -- definiteness of the frozen Hessian, then rewrite the matrix action back to `hessianAt`.
      calc
        0 < dotProduct y ((hessianAt f h.xStar : Point →ₗ[ℝ] Point) y) := hHessianPos
        _ = inner ℝ ((hessianAt f h.xStar) y) y := dotProduct_eq_inner_rev _ _
        _ = inner ℝ y ((hessianAt f h.xStar) y) := by
              rw [real_inner_comm]
    -- Positive definiteness of the frozen Hessian matrix is exactly positivity of the Hessian
    -- quadratic form at `h.xStar`.
    simpa [hessianQuadraticAt] using hQuadPos
  rcases exists_neighborhoodHessianBounds_of_contDiff_posDef hC2nhds hPosDefQuad with
    ⟨ρ0, m, M, hρ0_pos, hm_pos, hmM, hBallC2, hBallHessian⟩
  let ρ : ℝ := min ρ0 h.ε
  have hρ_pos : 0 < ρ := by
    -- Keep the strong-monotonicity ball inside both the Chapter 3 Hessian band and the Chapter 5
    -- source ball.
    dsimp [ρ]
    exact lt_min hρ0_pos h.ε_pos
  have hρ_le_ε : ρ ≤ h.ε := by
    dsimp [ρ]
    exact min_le_right _ _
  let U : Set Point := Metric.ball h.xStar ρ
  have hU_open : IsOpen U := by
    simp [U]
  have hU_convex : Convex ℝ U := by
    simpa [U] using convex_ball h.xStar ρ
  have hUC2 : ContDiffOn ℝ 2 f U := by
    -- Restrict the Chapter 3 `C²` ball to the smaller radius chosen above.
    refine hBallC2.mono ?_
    intro z hz
    exact Metric.ball_subset_ball (min_le_left ρ0 h.ε) hz
  have hStrongMono :
      stronglyMonotoneOperatorOn (fun z : U ↦ gradient f z) Set.univ := by
    -- Convert the uniform Hessian lower bound on the smaller ball into strong monotonicity of
    -- `gradient f` on that same ball.
    refine
      (gradientStrongMonotoneOn_iff_iteratedFDeriv_uniformly_pos
        hU_open hU_convex hUC2).2 ?_
    refine ⟨m, hm_pos, ?_⟩
    intro z hz u
    exact (hBallHessian (Metric.ball_subset_ball (min_le_left ρ0 h.ε) hz) u).1
  rcases hStrongMono with ⟨c, hc_pos, hmono⟩
  refine ⟨ρ, hρ_pos, hρ_le_ε, ?_⟩
  intro x xNext hx hxNext hne
  have hMonoStep :
      c * ‖xNext - x‖ ^ (2 : ℕ) ≤
        inner ℝ (gradient f xNext - gradient f x) (xNext - x) := by
    -- Specialize strong monotonicity to the two nearby points.
    simpa [sub_eq_add_neg, mul_comm] using
      (hmono (x := (⟨xNext, hxNext⟩ : U)) (y := (⟨x, hx⟩ : U)) (by simp) (by simp))
  have hStepPos : 0 < ‖xNext - x‖ ^ (2 : ℕ) := by
    exact pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) 2
  have hLeftPos : 0 < c * ‖xNext - x‖ ^ (2 : ℕ) := by
    exact mul_pos hc_pos hStepPos
  have hCurvInner :
      0 < inner ℝ (gradient f xNext - gradient f x) (xNext - x) := by
    exact lt_of_lt_of_le hLeftPos hMonoStep
  -- Return once from the inner-product spelling to the `dotProduct` spelling used by the
  -- stopping-aware curvature API.
  rw [dotProduct_eq_inner_rev]
  simpa using hCurvInner

/-- Helper for Theorem 5 4 15: one common radius can be chosen so that both the local
one-third coefficient bound and the strict secant-curvature bound hold on the same ball around
`h.xStar`. -/
theorem dfpStoppingCommonCurvatureRadius
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ρ > 0, ρ ≤ h.ε ∧
      (∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3)) ∧
      (∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) := by
  rcases chooseDfpStoppingRadius h h_oneThird with ⟨ρσ, hρσ_pos, hρσ_le, hσ⟩
  rcases gradientSecantCurvature_pos_onSmallBall h with ⟨ρc, hρc_pos, hρc_le, hcurv⟩
  let ρ : ℝ := min ρσ ρc
  have hρ_pos : 0 < ρ := by
    -- Intersect the one-third ball and the curvature ball.
    dsimp [ρ]
    exact lt_min hρσ_pos hρc_pos
  have hρ_le : ρ ≤ h.ε := by
    -- The common ball still lies inside the distinguished source ball.
    dsimp [ρ]
    exact le_trans (min_le_left _ _) hρσ_le
  refine ⟨ρ, hρ_pos, hρ_le, ?_, ?_⟩
  · intro x xNext hx hxNext
    have hxσ : x ∈ Metric.ball h.xStar ρσ := by
      -- Promote the common-radius membership to the one-third-radius membership.
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxnorm' : ‖x - h.xStar‖ < ρσ := by
        calc
          ‖x - h.xStar‖ < ρ := hxnorm
          _ ≤ ρσ := by
            dsimp [ρ]
            exact min_le_left _ _
      simpa [Metric.mem_ball, dist_eq_norm] using hxnorm'
    have hxNextσ : xNext ∈ Metric.ball h.xStar ρσ := by
      -- The same radius comparison applies to the next iterate.
      have hxnextnorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      have hxnextnorm' : ‖xNext - h.xStar‖ < ρσ := by
        calc
          ‖xNext - h.xStar‖ < ρ := hxnextnorm
          _ ≤ ρσ := by
            dsimp [ρ]
            exact min_le_left _ _
      simpa [Metric.mem_ball, dist_eq_norm] using hxnextnorm'
    -- Reuse the one-third bound on the smaller common ball.
    exact hσ x xNext hxσ hxNextσ
  · intro x xNext hx hxNext hne
    have hxc : x ∈ Metric.ball h.xStar ρc := by
      -- Promote the common-radius membership to the curvature-radius membership.
      have hxnorm : ‖x - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hx
      have hxnorm' : ‖x - h.xStar‖ < ρc := by
        calc
          ‖x - h.xStar‖ < ρ := hxnorm
          _ ≤ ρc := by
            dsimp [ρ]
            exact min_le_right _ _
      simpa [Metric.mem_ball, dist_eq_norm] using hxnorm'
    have hxNextc : xNext ∈ Metric.ball h.xStar ρc := by
      -- The same radius comparison applies to the next iterate.
      have hxnextnorm : ‖xNext - h.xStar‖ < ρ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hxNext
      have hxnextnorm' : ‖xNext - h.xStar‖ < ρc := by
        calc
          ‖xNext - h.xStar‖ < ρ := hxnextnorm
          _ ≤ ρc := by
            dsimp [ρ]
            exact min_le_right _ _
      simpa [Metric.mem_ball, dist_eq_norm] using hxnextnorm'
    -- Reuse the curvature theorem on the smaller common ball.
    exact hcurv x xNext hxc hxNextc hne

/-- Helper for Theorem 5 4 15: a stopping-aware Jacobian iteration built on the local source
ball `Metric.ball h.xStar h.ε` can be viewed as an iteration on the original domain `D`,
because every iterate in the smaller ball already lies in `D`. -/
abbrev jacobianIteration_ofBallSubsetDomain
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε) (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0) :
    JacobianQuasiNewtonIteration D (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0 :=
  { x := AJ.x,
      B := AJ.B,
      x_zero := AJ.x_zero,
      B_zero := AJ.B_zero,
      iterates_mem := fun k ↦ h.ball_subset_domain (AJ.iterates_mem k),
      in_dom := AJ.in_dom,
      matrices_invertible := AJ.matrices_invertible,
      step_eq := AJ.step_eq,
      update_mem := AJ.update_mem }

/-- Helper for Theorem 5 4 15: if one admissibility domain is contained in another, a
stopping-aware Jacobian iteration on the smaller domain can be reused on the larger one by
weakening only the `in_dom` field. -/
abbrev jacobianIteration_ofDomSubsetDom
    {D : Set Point} {f : Point → ℝ}
    {domU₁ domU₂ : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (hDom : domU₁ ⊆ domU₂)
    (AJ :
      JacobianQuasiNewtonIteration
        D
        (gradient f)
        domU₁
        (dfpStoppingUpdateFunction f)
        x0
        B0) :
    JacobianQuasiNewtonIteration
      D
      (gradient f)
      domU₂
      (dfpStoppingUpdateFunction f)
      x0
      B0 :=
  { x := AJ.x,
      B := AJ.B,
      x_zero := AJ.x_zero,
      B_zero := AJ.B_zero,
      iterates_mem := AJ.iterates_mem,
      in_dom := fun k ↦ hDom (AJ.in_dom k),
      matrices_invertible := AJ.matrices_invertible,
      step_eq := AJ.step_eq,
      update_mem := AJ.update_mem }

/-- Helper for Theorem 5 4 15: promoting a Jacobian iteration from the source ball to `D` does
not change its iterate sequence. -/
@[simp] theorem jacobianIteration_ofBallSubsetDomain_x
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε) (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0) :
    (jacobianIteration_ofBallSubsetDomain h AJ).x = AJ.x :=
  rfl

/-- Helper for Theorem 5 4 15: promoting a Jacobian iteration from the source ball to `D` does
not change its Jacobian approximation sequence. -/
@[simp] theorem jacobianIteration_ofBallSubsetDomain_B
    {D : Set Point} {f : Point → ℝ}
    {domU : Set (Point × Operator)} {x0 : Point} {B0 : Operator}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε) (gradient f) domU (dfpStoppingUpdateFunction f) x0 B0) :
    (jacobianIteration_ofBallSubsetDomain h AJ).B = AJ.B :=
  rfl

/-- Helper for Theorem 5 4 15: if a stopping-aware Jacobian iteration stays inside the local
Lyapunov domain `dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom`, then
the small-ball secant-curvature witness immediately yields the active-stage curvature condition
required by the DFP transport step. -/
theorem jacobianStoppingCurvature_onLyapunovDom
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ δDom : ℝ} {x0 : Point} {B0 : Operator}
    (AJ :
      JacobianQuasiNewtonIteration
        D
        (gradient f)
        (dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
        (dfpStoppingUpdateFunction f)
        x0
        B0)
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) :
    ∀ k : ℕ, gradient f (AJ.x k) ≠ 0 →
      0 < dotProduct
        (AJ.x (k + 1) - AJ.x k)
        (gradient f (AJ.x (k + 1)) - gradient f (AJ.x k)) := by
  intro k hgrad
  have hxk : AJ.x k ∈ Metric.ball h.xStar ρ := (AJ.in_dom k).1
  have hxnext : AJ.x (k + 1) ∈ Metric.ball h.xStar ρ := (AJ.in_dom (k + 1)).1
  -- The Lyapunov-domain projection gives exactly the two ball-membership hypotheses needed by
  -- the earlier active-stage curvature bridge.
  exact
    jacobianStopping_activeCurvature_pos_of_ball
      h
      AJ
      hcurvBall
      k
      hxk
      hxnext
      hgrad

/-- Helper for Theorem 5 4 15: the theorem-local coupled Lyapunov domain keeps the iterate in
the fixed curvature ball and tracks the combined point/Jacobian budget used to prove forward
invariance for the stopping-aware DFP update. -/
private def dfpStoppingCoupledDom
    (xStar : Point) (DFstar : Operator) (γ ρ δ : ℝ) :
    Set (Point × Operator) :=
  {p | p.1 ∈ Metric.ball xStar ρ ∧ ‖p.2 - DFstar‖ + 6 * γ * ‖p.1 - xStar‖ ≤ 2 * δ}

/-- Helper for Theorem 5 4 15: forgetting the coupled budget recovers the public stopping-aware
Lyapunov box domain. -/
private theorem dfpStoppingCoupledDom_subset_lyapunovDom
    {xStar : Point} {DFstar : Operator} {γ ρ δ : ℝ}
    (hγ : 0 ≤ γ) :
    dfpStoppingCoupledDom xStar DFstar γ ρ δ ⊆
      dfpStoppingLyapunovDom xStar DFstar ρ (2 * δ) := by
  intro p hp
  refine ⟨hp.1, ?_⟩
  -- The coupled-domain budget is stronger than the public operator-tube condition.
  nlinarith [hp.2, hγ, norm_nonneg (p.1 - xStar)]

/-- Helper for Theorem 5 4 15: the coupled-domain budget immediately bounds the current
operator error by `2 * δ` once the nonnegative point contribution is dropped. -/
private theorem dfpStoppingCoupledDom_operatorError_le
    {xStar x : Point} {DFstar B : Operator} {γ ρ δ : ℝ}
    (hγ : 0 ≤ γ)
    (hdom : (x, B) ∈ dfpStoppingCoupledDom xStar DFstar γ ρ δ) :
    ‖B - DFstar‖ ≤ 2 * δ := by
  -- The coupled-domain inequality already contains the required operator tube as its first term.
  nlinarith [hdom.2, hγ, norm_nonneg (x - xStar)]

/-- Helper for Theorem 5 4 15: on the active branch, the quasi-Newton step cannot be
stationary because applying the current inverse back through `B` would force the gradient to
vanish. -/
private theorem quasiNewtonNextIterate_ne_of_gradient_ne_zero
    {f : Point → Point} {x : Point} {B : Operator}
    (hB : B.IsInvertible)
    (hfx : f x ≠ 0) :
    quasiNewtonNextIterate f x B ≠ x := by
  intro hstep
  have hstep' : x - B.inverse (f x) = x := by
    simpa [quasiNewtonNextIterate] using hstep
  have hmap :
      B x - f x = B x := by
    simpa [ContinuousLinearMap.map_sub, hB.self_apply_inverse] using congrArg B hstep'
  have hplus : B x + 0 = B x + f x := by
    simpa [sub_eq_iff_eq_add] using hmap
  have hzero : (0 : Point) = f x := add_left_cancel hplus
  exact hfx (by simpa using hzero.symm)

/-- Helper for Theorem 5 4 15: inside the common curvature ball, an active stopping-aware DFP
step inherits the strict secant-curvature positivity needed for the DFP denominator package. -/
private theorem dfpStoppingActiveCurvaturePos
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    {x : Point} {B : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ)
    (hB : B.IsInvertible)
    (hgrad : gradient f x ≠ 0) :
    0 < dotProduct
      (quasiNewtonNextIterate (gradient f) x B - x)
      (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x) := by
  -- The common-ball curvature witness applies once the active quasi-Newton step is known to move.
  exact
    hcurvBall
      x
      (quasiNewtonNextIterate (gradient f) x B)
      hx
      hxnext
      (quasiNewtonNextIterate_ne_of_gradient_ne_zero (f := gradient f) hB hgrad)

/-- Helper for Theorem 5 4 15: inside a positive-radius curvature ball, any zero of `gradient f`
must already be the distinguished stationary point `h.xStar`. -/
private theorem eq_xStar_of_gradient_eq_zero_on_curvatureBall
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρ_pos : 0 < ρ)
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    {x : Point}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hgrad : gradient f x = 0) :
    x = h.xStar := by
  by_cases hxStar : x = h.xStar
  · exact hxStar
  · have hxStarBall : h.xStar ∈ Metric.ball h.xStar ρ := by
      simpa [Metric.mem_ball] using hρ_pos
    have hxStarNe : h.xStar ≠ x := by
      exact fun hEq ↦ hxStar hEq.symm
    -- Apply the local curvature witness to `x` and `x*`; the secant pairing collapses to `0`
    -- because both endpoint gradients vanish.
    have hcurv :
        0 < dotProduct (h.xStar - x) (gradient f h.xStar - gradient f x) := by
      exact hcurvBall x h.xStar hx hxStarBall hxStarNe
    have hzero :
        dotProduct (h.xStar - x) (gradient f h.xStar - gradient f x) = 0 := by
      simp [h.gradient_eq_zero, hgrad]
    exact False.elim <| lt_irrefl (0 : ℝ) <| hzero ▸ hcurv

/-- Helper for Theorem 5 4 15: a uniform inverse bound and a uniform Jacobian-error bound
contract one stopping-aware Jacobian step by a factor `1 / 2` relative to the current iterate
error. -/
private theorem halfCurrentNextError_of_uniformBounds
    {D : Set Point} {F : Point → Point}
    (hF : HasQuasiNewtonLocalConvergenceAssumptions D F)
    {x : Point} {B : Operator} {ξ ε δ : ℝ}
    (hx : x ∈ D)
    (hB : B.IsInvertible)
    (hinv : ‖B.inverse‖ ≤ ξ)
    (hBclose : ‖B - fderiv ℝ F hF.xStar‖ ≤ 2 * δ)
    (hxerr : ‖x - hF.xStar‖ ≤ ε)
    (hcontract : ξ * (max hF.gamma 0 * ε + 2 * δ) ≤ 1 / 2) :
    ‖quasiNewtonNextIterate F x B - hF.xStar‖ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ := by
  have hξ_nonneg : 0 ≤ ξ := le_trans (norm_nonneg _) hinv
  have hinner :
      (max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) * ‖x - hF.xStar‖ ≤
        (max hF.gamma 0 * ε + 2 * δ) * ‖x - hF.xStar‖ := by
    have hγ_nonneg : 0 ≤ max hF.gamma 0 := by
      simp
    have hleft :
        max hF.gamma 0 * ‖x - hF.xStar‖ ≤ max hF.gamma 0 * ε := by
      exact mul_le_mul_of_nonneg_left hxerr hγ_nonneg
    have hcoeff :
        max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖ ≤
          max hF.gamma 0 * ε + 2 * δ := by
      nlinarith [hleft, hBclose]
    exact mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)
  -- Route correction: prove the one-step contraction directly from the current error bound
  -- instead of forcing the generic dyadic package into this local support estimate.
  calc
    ‖quasiNewtonNextIterate F x B - hF.xStar‖
        ≤ ‖B.inverse‖ *
            ((max hF.gamma 0 * ‖x - hF.xStar‖ + ‖B - fderiv ℝ F hF.xStar‖) *
              ‖x - hF.xStar‖) := quasiNewtonNextError_le hF hx hB
    _ ≤ ξ * ((max hF.gamma 0 * ε + 2 * δ) * ‖x - hF.xStar‖) := by
          exact mul_le_mul hinv hinner (by positivity) hξ_nonneg
    _ = (ξ * (max hF.gamma 0 * ε + 2 * δ)) * ‖x - hF.xStar‖ := by
          ring
    _ ≤ (1 / 2 : ℝ) * ‖x - hF.xStar‖ := by
          exact mul_le_mul_of_nonneg_right hcontract (norm_nonneg _)

/-- Helper for Theorem 5 4 15: the explicit cutoff `δ ≤ 3 / (26 ξ)` and the coupled-domain
point budget `γ ‖x - x*‖ ≤ δ / 3` force the standard half-step contraction coefficient below
`1 / 2`. -/
private theorem dfpStoppingContractBudget
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {x : Point} {ξ δ : ℝ}
    (hξ_pos : 0 < ξ)
    (hGammaCurrent : h.γ * ‖x - h.xStar‖ ≤ δ / 3)
    (hδ_le : δ ≤ 3 / (26 * ξ)) :
    ξ * (h.γ * ‖x - h.xStar‖ + 2 * δ) ≤ 1 / 2 := by
  have hdeltaScaled : ξ * δ ≤ 3 / 26 := by
    have htmp := mul_le_mul_of_nonneg_left hδ_le (le_of_lt hξ_pos)
    have hrewrite : ξ * (3 / (26 * ξ)) = (3 : ℝ) / 26 := by
      field_simp [hξ_pos.ne']
    exact htmp.trans_eq hrewrite
  have hgammaScaled : ξ * (h.γ * ‖x - h.xStar‖) ≤ 1 / 26 := by
    have htmp := mul_le_mul_of_nonneg_left hGammaCurrent (le_of_lt hξ_pos)
    have hthird : ξ * (δ / 3) = (ξ * δ) / 3 := by ring
    rw [hthird] at htmp
    have hbound : (ξ * δ) / 3 ≤ (1 : ℝ) / 26 := by
      nlinarith [hdeltaScaled]
    exact htmp.trans hbound
  -- Collect the two explicit budget pieces into the published `1 / 2` cutoff.
  nlinarith [hdeltaScaled, hgammaScaled]

/-- Helper for Theorem 5 4 15: a rank-one matrix `u vᵀ` has operator norm at most
`‖u‖ ‖v‖`. This is the matrix-side bound needed when converting the DFP residual form into an
operator-tube estimate. -/
private theorem vecMulVec_opNorm_le_mul_local
    (u v : Point) :
    ‖Matrix.vecMulVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  let T : Point →L[ℝ] Point :=
    ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) (Matrix.vecMulVec u v))
  have hbound :
      ∀ z : Point, ‖T z‖ ≤ (‖u‖ * ‖v‖) * ‖z‖ := by
    intro z
    have hTz : T z = dotProduct z v • u := by
      -- Evaluate the transported rank-one matrix once on `z`.
      change Matrix.toEuclideanLin (Matrix.vecMulVec u v) z = dotProduct z v • u
      rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply]
      simp [Matrix.vecMulVec_mulVec, dotProduct_comm]
    -- The scalar coefficient is controlled by Cauchy-Schwarz, leaving the product bound.
    calc
      ‖T z‖ = ‖dotProduct z v • u‖ := by
            rw [hTz]
      _ = ‖dotProduct z v‖ * ‖u‖ := by
            rw [norm_smul]
      _ ≤ (‖z‖ * ‖v‖) * ‖u‖ := by
            gcongr
            simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm,
              mul_comm] using
              (norm_inner_le_norm (𝕜 := ℝ) z v)
      _ = (‖u‖ * ‖v‖) * ‖z‖ := by
            ring
  have hOpNorm :
      ‖T‖ ≤ ‖u‖ * ‖v‖ := by
    -- Convert the pointwise estimate into the operator-norm bound for `T`.
    exact
      ContinuousLinearMap.opNorm_le_bound
        T
        (mul_nonneg (norm_nonneg u) (norm_nonneg v))
        hbound
  -- Transport the operator norm back to the matrix owner.
  calc
    ‖Matrix.vecMulVec u v‖ = ‖T‖ := by
          simpa [T] using (Matrix.l2_opNorm_toEuclideanCLM (Matrix.vecMulVec u v)).symm
    _ ≤ ‖u‖ * ‖v‖ := hOpNorm

/-- Helper for Theorem 5 4 15: under the one-third weighted secant bound, the residual rank-one
term in the normalized DFP update is already `O(βk)`. This isolates the only genuinely nonlinear
piece of the active weighted-closing estimate. -/
private theorem weightedSecantCurvatureBounds_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v ∧
      dotProduct v u ≠ 0 ∧
      ‖v‖ ≤ (1 + βk) * ‖u‖ := by
  have hβk_lt_one : βk < 1 := by
    nlinarith [hβk.2]
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have habs :
      |dotProduct u (v - u)| ≤ βk * ‖u‖ ^ (2 : ℕ) := by
    -- Expand the residual pairing and bound it by Cauchy-Schwarz and the assumed residual size.
    calc
      |dotProduct u (v - u)| = ‖inner ℝ (v - u) u‖ := by
            rw [dotProduct_eq_inner_rev]
            simp [Real.norm_eq_abs]
      _ ≤ ‖v - u‖ * ‖u‖ := norm_inner_le_norm _ _
      _ ≤ (βk * ‖u‖) * ‖u‖ := by
            gcongr
      _ = βk * ‖u‖ ^ (2 : ℕ) := by
            ring
  have hcurvLower :
      (1 - βk) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v := by
    have hdot_ge : -(βk * ‖u‖ ^ (2 : ℕ)) ≤ dotProduct u (v - u) :=
      (abs_le.mp habs).1
    have huu :
        dotProduct u u = ‖u‖ ^ (2 : ℕ) := by
      rw [dotProduct_eq_inner_rev]
      simpa using inner_self_eq_norm_sq_to_K u
    calc
      (1 - βk) * ‖u‖ ^ (2 : ℕ) = ‖u‖ ^ (2 : ℕ) - βk * ‖u‖ ^ (2 : ℕ) := by
            ring
      _ ≤ dotProduct u u + dotProduct u (v - u) := by
            rw [huu]
            linarith
      _ = dotProduct u v := by
            rw [dotProduct_sub]
            ring
  have hcurvPos : 0 < dotProduct u v := by
    have hu_sq_pos : 0 < ‖u‖ ^ (2 : ℕ) := by
      positivity
    have hleft_pos : 0 < (1 - βk) * ‖u‖ ^ (2 : ℕ) := by
      exact mul_pos (by linarith) hu_sq_pos
    exact lt_of_lt_of_le hleft_pos hcurvLower
  have hcurvNe :
      dotProduct v u ≠ 0 := by
    -- The secant denominator is strictly positive, hence nonzero.
    exact ne_of_gt (by simpa [dotProduct_comm] using hcurvPos)
  have hvNorm :
      ‖v‖ ≤ (1 + βk) * ‖u‖ := by
    have hvAdd :
        ‖v‖ ≤ ‖v - u‖ + ‖u‖ := by
      -- Split `v` into the model step `u` plus the residual correction `v - u`.
      simpa [sub_eq_add_neg, add_assoc, add_left_comm, add_comm] using
        (norm_add_le (v - u) u)
    calc
      ‖v‖ ≤ ‖v - u‖ + ‖u‖ := hvAdd
      _ ≤ βk * ‖u‖ + ‖u‖ := by
            gcongr
      _ = (1 + βk) * ‖u‖ := by
            ring
  exact ⟨hcurvLower, hcurvNe, hvNorm⟩

/-- Helper for Theorem 5 4 15: under the one-third weighted secant bound, the residual rank-one
term in the normalized DFP update is already `O(βk)`. This isolates the only genuinely nonlinear
piece of the active weighted-closing estimate. -/
private theorem weightedResidualBucket_le_beta_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0)
    (hcurv : 0 < dotProduct u v) :
    ‖(dotProduct u v)⁻¹ • Matrix.vecMulVec (v - u) (v - u)‖ ≤ βk := by
  let r : Point := v - u
  have hcurvLower :
      (1 - βk) * ‖u‖ ^ (2 : ℕ) ≤ dotProduct u v := by
    -- The standard weighted secant package turns the one-third residual bound into a positive
    -- lower bound for the DFP secant denominator.
    exact (weightedSecantCurvatureBounds_local hβk hres hu).1
  have hrSq :
      ‖r‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := by
    -- Square the residual estimate once so the rank-one operator bound becomes algebraic.
    have hrNonneg : 0 ≤ ‖r‖ := norm_nonneg _
    have hβuNonneg : 0 ≤ βk * ‖u‖ := mul_nonneg hβk.1 (norm_nonneg _)
    have : ‖r‖ * ‖r‖ ≤ (βk * ‖u‖) * (βk * ‖u‖) := by
      exact mul_le_mul hres hres hrNonneg hβuNonneg
    simpa [r, pow_two, mul_assoc, mul_left_comm, mul_comm] using this
  have hrSqLeBetaCurv :
      ‖r‖ ^ (2 : ℕ) ≤ βk * dotProduct u v := by
    have hβmul :
        βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) ≤ βk * ((1 - βk) * ‖u‖ ^ (2 : ℕ)) := by
      have hcoef : βk ^ (2 : ℕ) ≤ βk * (1 - βk) := by
        nlinarith [hβk.1, hβk.2]
      simpa [mul_assoc] using
        mul_le_mul_of_nonneg_right hcoef (pow_nonneg (norm_nonneg u) 2)
    -- Spend the denominator lower bound only after the quadratic residual estimate is in place.
    calc
      ‖r‖ ^ (2 : ℕ) ≤ βk ^ (2 : ℕ) * ‖u‖ ^ (2 : ℕ) := hrSq
      _ ≤ βk * ((1 - βk) * ‖u‖ ^ (2 : ℕ)) := hβmul
      _ ≤ βk * dotProduct u v := by
            have hβk_nonneg : 0 ≤ βk := hβk.1
            gcongr
  let ρ : ℝ := dotProduct u v
  have hScaledRankOne :
      ρ⁻¹ • Matrix.vecMulVec r r = Matrix.vecMulVec ((ρ⁻¹ : ℝ) • r) r := by
    -- Repackage the scaled rank-one term so the previous operator-norm lemma applies directly.
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  have hScaledBound :
      ‖ρ⁻¹ • Matrix.vecMulVec r r‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖r‖ := by
    rw [hScaledRankOne]
    exact vecMulVec_opNorm_le_mul_local ((ρ⁻¹ : ℝ) • r) r
  -- Convert the rank-one operator norm to a scalar quotient and divide by the secant curvature.
  calc
    ‖ρ⁻¹ • Matrix.vecMulVec r r‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖r‖ := hScaledBound
    _ = |ρ|⁻¹ * ‖r‖ ^ (2 : ℕ) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring
    _ = ‖r‖ ^ (2 : ℕ) / dotProduct u v := by
          rw [show ρ = dotProduct u v by rfl, abs_of_pos hcurv]
          field_simp [hcurv.ne']
    _ ≤ βk := by
          exact (div_le_iff₀ hcurv).2 hrSqLeBetaCurv

/-- Helper for Theorem 5 4 15: after normalizing the active secant residual by the positive
weighted step length, the scalar correction factor is already bounded by `1 / 2` under the
one-third coefficient package. -/
private theorem weightedResidualCoefficient_le_half_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ 1 / 2 := by
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1mb_pos : 0 < 1 - βk := by
    nlinarith [hβk.2]
  have hresDiv : ‖v - u‖ / ‖u‖ ≤ βk := by
    -- Divide the weighted residual estimate by the positive step norm once.
    exact (div_le_iff₀ hu_norm_pos).2 hres
  have hscale : (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (1 - βk)⁻¹ * βk := by
    -- The remaining scalar factor is monotone in the residual quotient.
    gcongr
  have hhalf : (1 - βk)⁻¹ * βk ≤ (1 / 2 : ℝ) := by
    have hmain : βk / (1 - βk) ≤ (1 / 2 : ℝ) := by
      refine (div_le_iff₀ h1mb_pos).2 ?_
      nlinarith [hβk.2]
    -- Rewrite the scalar quotient back to the multiplicative spelling used in the file.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hmain
  exact hscale.trans hhalf

/-- Helper for Theorem 5 4 15: on the one-third secant range, the same normalized residual
coefficient is in fact `O(βk)`. This is the coarse scalar estimate used by the direct
stopping-aware orbit route. -/
private theorem weightedResidualCoefficient_le_threeHalves_mul_beta_local
    {βk : ℝ} {u v : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖v - u‖ ≤ βk * ‖u‖)
    (hu : u ≠ 0) :
    (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (3 / 2 : ℝ) * βk := by
  have hu_norm_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have h1mb_pos : 0 < 1 - βk := by
    nlinarith [hβk.2]
  have hresDiv : ‖v - u‖ / ‖u‖ ≤ βk := by
    -- Divide the weighted residual estimate by the positive step norm once.
    exact (div_le_iff₀ hu_norm_pos).2 hres
  have hscale : (1 - βk)⁻¹ * (‖v - u‖ / ‖u‖) ≤ (1 - βk)⁻¹ * βk := by
    -- The normalized coefficient is monotone in the residual quotient.
    gcongr
  have hmain : (1 - βk)⁻¹ * βk ≤ (3 / 2 : ℝ) * βk := by
    have hbound : βk / (1 - βk) ≤ (3 / 2 : ℝ) * βk := by
      refine (div_le_iff₀ h1mb_pos).2 ?_
      nlinarith [hβk.1, hβk.2]
    -- Rewrite the scalar quotient back to the multiplicative spelling used in this file.
    simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using hbound
  exact hscale.trans hmain

/-- Helper for Theorem 5 4 15: the weighted model residual `δ = ỹ - B̃ s̃` splits into the
transported secant residual minus the current weighted defect action. -/
private theorem weightedModelResidual_eq_secantResidual_sub_errorApply_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    δ = (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde := by
  dsimp
  -- Rewrite `B̃ s̃` once as `(1 + E) s̃` so the secant residual and defect action separate.
  calc
    yTilde - Matrix.toEuclideanLin Btilde sTilde
        = yTilde - Matrix.toEuclideanLin ((Btilde - 1) + 1) sTilde := by simp
    _ = yTilde -
          (Matrix.toEuclideanLin (Btilde - 1) sTilde + Matrix.toEuclideanLin 1 sTilde) := by
            simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec]
    _ = (yTilde - sTilde) - Matrix.toEuclideanLin (Btilde - 1) sTilde := by
          simp

/-- Helper for Theorem 5 4 15: applying the right projector to the weighted model residual keeps
the transported secant residual and the current weighted defect action as separate terms. -/
private theorem projectedModelResidual_through_projector_split_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    Matrix.toEuclideanLin Q.transpose δ =
      Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
        Matrix.toEuclideanLin (Q.transpose * E) sTilde := by
  dsimp
  set E : MatrixN := Btilde - 1
  set ρ : ℝ := dotProduct sTilde yTilde
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  -- Route correction: split the model residual before taking any rank-one norm estimate so the
  -- secant residual stays visible in the later active-stage closing step.
  rw [show yTilde - Matrix.toEuclideanLin Btilde sTilde =
      (yTilde - sTilde) - Matrix.toEuclideanLin E sTilde by
        simpa [E] using
          weightedModelResidual_eq_secantResidual_sub_errorApply_local Btilde sTilde yTilde]
  rw [LinearMap.map_sub, QuasiNewton.toEuclideanLin_mul_apply]

/-- Helper for Theorem 5 4 15: the symmetric BFGS Hessian update admits the compact projector
form built from the exact model image `B u` and the secant pair `(u, v)`. -/
private theorem bfgsHessianUpdate_eq_compactProjectorBase_local
    (B : MatrixN)
    (hB : B.IsSymm)
    (u v : Point)
    (hQuad : dotProduct u (Matrix.toEuclideanLin B u) ≠ 0) :
    bfgsHessianUpdate B u v =
      (1 - (dotProduct u (Matrix.toEuclideanLin B u))⁻¹ •
          Matrix.vecMulVec (Matrix.toEuclideanLin B u) u) *
        B *
        (1 - (dotProduct u v)⁻¹ • Matrix.vecMulVec u v) +
      (dotProduct u v)⁻¹ • Matrix.vecMulVec v v := by
  let a : Point := Matrix.toEuclideanLin B u
  let q : ℝ := dotProduct u (Matrix.toEuclideanLin B u)
  let ρ : ℝ := dotProduct u v
  have hq : q ≠ 0 := hQuad
  have hVecMul : Matrix.vecMul u B = Matrix.toEuclideanLin B u := by
    -- Symmetry turns the row factor `uᵀ B` into the column image `B u`.
    simpa [hB.eq] using Matrix.vecMul_transpose B u
  have hLeft :
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B =
        B - q⁻¹ • Matrix.vecMulVec a a := by
    -- Apply the left projector once and collapse `uᵀ B` to `a = B u`.
    ext i j
    simp [a, q, sub_eq_add_neg, Matrix.add_mul, Matrix.smul_mul, Matrix.vecMulVec_mul,
      Matrix.vecMulVec_apply, Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      Matrix.dotProduct_mulVec, hVecMul, hq]
  have hKillVec :
      (B - q⁻¹ • Matrix.vecMulVec a a).mulVec u = 0 := by
    -- The rank-one correction subtracts exactly `q⁻¹ * q * a` from the current image `B u`.
    have hdotne : B.mulVec u.ofLp ⬝ᵥ u.ofLp ≠ 0 := by
      simpa [a, q, dotProduct_comm] using hq
    ext i
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec]
    simp [a, q, Matrix.vecMulVec_mulVec]
    rw [dotProduct_comm]
    field_simp [hdotne]
    ring
  have hCore :
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v) =
        B - q⁻¹ • Matrix.vecMulVec a a := by
    calc
      (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v)
          = (B - q⁻¹ • Matrix.vecMulVec a a) * (1 - ρ⁻¹ • Matrix.vecMulVec u v) := by
              rw [hLeft]
      _ = (B - q⁻¹ • Matrix.vecMulVec a a) -
            ρ⁻¹ • Matrix.vecMulVec ((B - q⁻¹ • Matrix.vecMulVec a a).mulVec u) v := by
              simp [sub_eq_add_neg, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.add_mulVec,
                Matrix.neg_mulVec, Matrix.smul_mulVec]
      _ = B - q⁻¹ • Matrix.vecMulVec a a := by
            rw [hKillVec]
            simp
  have hExplicit :
      bfgsHessianUpdate B u v =
        B + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a := by
    simpa [a, q, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      bfgsHessianUpdate_eq_explicitBase B hB u v
  -- Match the explicit outer-product form against the compact projector form.
  calc
    bfgsHessianUpdate B u v = B + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a :=
      hExplicit
    _ = (1 - q⁻¹ • Matrix.vecMulVec a u) * B * (1 - ρ⁻¹ • Matrix.vecMulVec u v) +
          ρ⁻¹ • Matrix.vecMulVec v v := by
            rw [hCore]
            abel_nf
    _ = (1 - (dotProduct u (Matrix.toEuclideanLin B u))⁻¹ •
            Matrix.vecMulVec (Matrix.toEuclideanLin B u) u) *
          B *
          (1 - (dotProduct u v)⁻¹ • Matrix.vecMulVec u v) +
        (dotProduct u v)⁻¹ • Matrix.vecMulVec v v := by
          simp [a, q, ρ]

/-- Helper for Theorem 5 4 15: subtracting the identity from the compact BFGS stage exposes the
current defect together with the two explicit rank-one correction terms. -/
private theorem bfgsDefect_eq_mixedProjector_add_correctionBundle_local
    (B : MatrixN) (hB : Matrix.IsSymm B) (u v : Point)
    (_hρ : dotProduct u v ≠ 0)
    (hq : dotProduct u (Matrix.toEuclideanLin B u) ≠ 0) :
    let E : MatrixN := B - 1
    let a : Point := Matrix.toEuclideanLin B u
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    bfgsHessianUpdate B u v - 1 =
      E + ρ⁻¹ • Matrix.vecMulVec v v - q⁻¹ • Matrix.vecMulVec a a := by
  dsimp
  -- Rewrite the update to the explicit base form and isolate the current defect `E = B - 1`.
  rw [bfgsHessianUpdate_eq_explicitBase B hB u v]
  abel_nf

/-- Helper for Theorem 5 4 15: multiplying the square-root-weighted defect norm by the
normalized DFP angle recovers the transported defect ratio
`‖(B̃ - 1) s̃‖ / ‖s̃‖`. -/
private theorem weightedNorm_mul_dfpErrorAngle_eq_weightedDefectRatio_local
    (G B : MatrixN) (s : Point) :
    let S : MatrixN := CFC.sqrt G
    dfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s =
      ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
          (Matrix.toEuclideanLin S s)‖ /
        ‖Matrix.toEuclideanLin S s‖ := by
  dsimp
  by_cases hden :
      dfpSqrtWeightedMatrixNorm G (B - G) *
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ =
        0
  · rcases mul_eq_zero.mp hden with hNorm | hStep
    · -- A zero weighted defect norm forces the transported defect matrix itself to vanish.
      have hMatrixZero :
          ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN)) = 0 := by
        simpa [dfpSqrtWeightedMatrixNorm] using hNorm
      simp [dfpErrorAngle, hden, hMatrixZero]
    · -- A zero weighted step makes the transported defect ratio vanish directly.
      simp [dfpErrorAngle, hden, hStep]
  · have hAngleEq :
        dfpErrorAngle G B s =
          ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (dfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖) := by
      -- Away from the guard, the normalized angle is exactly the weighted defect ratio.
      simpa using dfpErrorAngle_eq_weightedRatio_of_den_ne_local G B s hden
    have hNormNe : dfpSqrtWeightedMatrixNorm G (B - G) ≠ 0 := by
      intro hZero
      exact hden <| by simp [hZero]
    have hStepNe : ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ ≠ 0 := by
      intro hZero
      exact hden <| by simp [hZero]
    -- Cancel the weighted defect norm once so only the transported ratio survives.
    calc
      dfpSqrtWeightedMatrixNorm G (B - G) * dfpErrorAngle G B s
          =
        dfpSqrtWeightedMatrixNorm G (B - G) *
          (‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
              (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
            (dfpSqrtWeightedMatrixNorm G (B - G) *
              ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖)) := by
              rw [hAngleEq]
      _ =
        ‖Matrix.toEuclideanLin ((((CFC.sqrt G)⁻¹) * (B - G) * ((CFC.sqrt G)⁻¹) : MatrixN))
            (Matrix.toEuclideanLin (CFC.sqrt G) s)‖ /
          ‖Matrix.toEuclideanLin (CFC.sqrt G) s‖ := by
            field_simp [hNormNe, hStepNe, div_eq_mul_inv]

/-- Helper for Theorem 5 4 15: the normalized DFP angle already lies in `[0, 1]`, so later
projector estimates can use its scalar bounds without reopening the guarded denominator. -/
private theorem dfpErrorAngle_mem_Icc_local
    (A B : MatrixN) (s : Point) :
    dfpErrorAngle A B s ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases hden :
      dfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ =
        0
  · -- On the guarded zero-denominator branch, the normalized angle is definitionally `0`.
    simp [dfpErrorAngle, hden]
  · let E : MatrixN := (((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN)
    let u : Point := Matrix.toEuclideanLin (CFC.sqrt A) s
    have hden' : ‖E‖ * ‖u‖ ≠ 0 := by
      simpa [E, u, dfpSqrtWeightedMatrixNorm] using hden
    have hDenNonneg : 0 ≤ ‖E‖ * ‖u‖ := by
      exact mul_nonneg (norm_nonneg E) (norm_nonneg u)
    have hDenPos : 0 < ‖E‖ * ‖u‖ := by
      exact lt_of_le_of_ne hDenNonneg hden'.symm
    have hNumLe :
        ‖Matrix.toEuclideanLin E u‖ ≤ ‖E‖ * ‖u‖ := by
      -- Keep the weighted defect action in the exact `E/u` spelling expected by the operator
      -- norm bound.
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec E u
    have hAngleIcc :
        ‖Matrix.toEuclideanLin E u‖ / (‖E‖ * ‖u‖) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg (norm_nonneg _) hDenNonneg
      · exact (div_le_iff₀ hDenPos).2 (by simpa using hNumLe)
    have hAngleEq :
        dfpErrorAngle A B s =
          ‖Matrix.toEuclideanLin E u‖ / (‖E‖ * ‖u‖) := by
      simpa [E, u, dfpSqrtWeightedMatrixNorm] using
        (dfpErrorAngle_eq_weightedRatio_of_den_ne_local A B s hden)
    rw [hAngleEq]
    exact hAngleIcc

/-- Helper for Theorem 5 4 15: when the weighted defect matrix `E` is symmetric, the
transpose-side projector product is literally the transpose of the right-projector product. -/
private theorem leftProjectedNorm_eq_rightProjectedNorm_of_symm_local
    {Q E : MatrixN}
    (hEsymm : E.IsSymm) :
    (Q.transpose * E).transpose = E * Q := by
  -- Move the transpose across the product and then use symmetry of `E`.
  simp [Matrix.transpose_mul, hEsymm.eq]

/-- Helper for Theorem 5 4 15: the transpose-side projected defect action is controlled by the
same right-projector Frobenius norm used by the stable mixed-rank-one core estimate. -/
private theorem leftProjectedAction_norm_le_projectedCore_local
    {Q E : MatrixN} {u : Point}
    (hEsymm : E.IsSymm) :
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
      dfpFrobeniusNorm (E * Q) * ‖u‖ := by
  have hMulVec :
      ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        dfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := by
    -- First bound the transpose-side action by its own Frobenius norm.
    simpa [dfpFrobeniusNorm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, l2Norm, lpNorm] using
      (matrixMulVecTwoNorm_le_matrixFrobeniusNorm_mul_vectorTwoNorm
        (Q.transpose * E) u.ofLp)
  have hNormEq :
      dfpFrobeniusNorm (Q.transpose * E) = dfpFrobeniusNorm (E * Q) := by
    -- Then return to the right-projector spelling by transpose invariance of the Frobenius norm.
    simpa [dfpFrobeniusNorm, Matrix.transpose_mul, hEsymm.eq] using
      (Matrix.frobenius_norm_transpose (Q.transpose * E)).symm
  calc
    ‖Matrix.toEuclideanLin (Q.transpose * E) u‖ ≤
        dfpFrobeniusNorm (Q.transpose * E) * ‖u‖ := hMulVec
    _ = dfpFrobeniusNorm (E * Q) * ‖u‖ := by rw [hNormEq]

/-- Helper for Theorem 5 4 15: once the residual coefficient `c` is at most `1 / 2` and the
projector coefficient `a` lies in `[3 / 8, 1]`, the doubled projector factor is absorbed by the
source-style scalar bound
`sqrt(1 - (3 / 8) θ²) + (5 / 2) c`. -/
private theorem projectorScalarAbsorb_local
    {a c θ2 : ℝ}
    (hc_nonneg : 0 ≤ c)
    (hc_half : c ≤ 1 / 2)
    (ha : a ∈ Set.Icc (3 / 8 : ℝ) 1)
    (hθ2 : θ2 ∈ Set.Icc (0 : ℝ) 1) :
    (1 + c) * (Real.sqrt (1 - a * θ2) + c) ≤
      Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + (5 / 2 : ℝ) * c := by
  rcases ha with ⟨ha_low, ha_high⟩
  rcases hθ2 with ⟨hθ2_nonneg, hθ2_le_one⟩
  have hsqrt_arg_le_ref : 1 - a * θ2 ≤ 1 - (3 / 8 : ℝ) * θ2 := by
    nlinarith [ha_low]
  have hsqrt_le_one : Real.sqrt (1 - a * θ2) ≤ 1 := by
    refine (Real.sqrt_le_iff).2 ?_
    constructor
    · positivity
    · nlinarith [ha_high, hθ2_nonneg, hθ2_le_one]
  have hcsqrt_le : c * Real.sqrt (1 - a * θ2) ≤ c := by
    calc
      c * Real.sqrt (1 - a * θ2) ≤ c * 1 := by
        exact mul_le_mul_of_nonneg_left hsqrt_le_one hc_nonneg
      _ = c := by ring
  have hc_sq_le : c ^ (2 : ℕ) ≤ c / 2 := by
    have hmul : c * c ≤ c * (1 / 2 : ℝ) := by
      exact mul_le_mul_of_nonneg_left hc_half hc_nonneg
    nlinarith
  have hsqrt_le_ref :
      Real.sqrt (1 - a * θ2) ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) := by
    exact Real.sqrt_le_sqrt hsqrt_arg_le_ref
  calc
    (1 + c) * (Real.sqrt (1 - a * θ2) + c)
        = Real.sqrt (1 - a * θ2) + c * Real.sqrt (1 - a * θ2) + c + c ^ (2 : ℕ) := by
            ring
    _ ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + c + c + c ^ (2 : ℕ) := by
          nlinarith
    _ ≤ Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + c + c + c / 2 := by
          nlinarith
    _ = Real.sqrt (1 - (3 / 8 : ℝ) * θ2) + (5 / 2 : ℝ) * c := by
          ring

/-- Helper for Theorem 5 4 15: the transpose-side projector sends the weighted model residual
`δ = v - B u` to the exact linear combination `(q / ρ) v - a`, where
`a = B u`, `ρ = uᵀ v`, and `q = uᵀ a`. -/
private theorem projectedModelResidual_eq_scaledSecant_minus_action_local
    (B : MatrixN) (u v : Point)
    (hρ : dotProduct u v ≠ 0) :
    let a : Point := Matrix.toEuclideanLin B u
    let δ : Point := v - a
    let ρ : ℝ := dotProduct u v
    let q : ℝ := dotProduct u a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
    Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a := by
  let a : Point := Matrix.toEuclideanLin B u
  let δ : Point := v - a
  let ρ : ℝ := dotProduct u v
  let q : ℝ := dotProduct u a
  let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec u v
  change Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • v - a
  -- Expand the projector action in the frozen `(a, δ, ρ, q, Q)` spelling once and collect the
  -- resulting scalar terms directly.
  apply WithLp.ofLp_injective
  ext i
  simp [Q, δ, a, q, ρ, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub,
    Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub]
  field_simp [hρ]
  ring

/-- Helper for Theorem 5 4 15: after isolating the current weighted defect
`E = B̃ - 1`, the next BFGS defect splits into the right-projector core `E * Q`, the explicit
secant-residual bucket, and one mixed cross-correction term written in the stable
`Matrix.toEuclideanLin Q.transpose δ` spelling. -/
private theorem bfgsDefect_eq_projectorCore_add_crossCorrection_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hProjResidual :
      Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • yTilde - a := by
    -- Normalize the projected model residual once so the remaining matrix identity stays
    -- algebraic in the frozen `(E, a, ρ, q, Q)` spelling.
    simpa [a, δ, ρ, q, Q] using
      projectedModelResidual_eq_scaledSecant_minus_action_local Btilde sTilde yTilde hρ
  have hSplit :
      E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a =
        E * Q +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
    have hErrorApply :
        Matrix.toEuclideanLin E sTilde = a - sTilde := by
      -- Rewrite the current defect action once as the current weighted BFGS action minus the
      -- identity action on the frozen step.
      simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
    have hCore :
        E * Q = E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde := by
      -- Expand the right-projector factor only once so the later cancellation happens at the
      -- rank-one level instead of in a fully flattened coordinate expression.
      ext i j
      simp [Q, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply,
        Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
    have hCross :
        q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) =
          ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a := by
      -- Pull the scalar `q / ρ` out of the outer product first, then cancel the duplicated `q`
      -- against `q⁻¹`.
      ext i j
      simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
      field_simp [hq]
    calc
      E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a
          = E * Q + ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde +
              ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
                rw [hCore]
                abel_nf
      _ = E * Q + ρ⁻¹ • Matrix.vecMulVec (a - sTilde) yTilde +
            ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
              rw [hErrorApply]
      _ = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
              ext i j
              simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
              ring
      _ = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
              rw [hCross]
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        = E + ρ⁻¹ • Matrix.vecMulVec yTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
            -- First expose the exact explicit BFGS defect bundle from the proved base formula.
            simpa [E, a, ρ, q] using
              bfgsDefect_eq_mixedProjector_add_correctionBundle_local
                Btilde hBtilde sTilde yTilde hρ hq
    _ =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := hSplit
    _ =
      E * Q +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
            rw [hProjResidual]

/-- Helper for Theorem 5 4 15: split the mixed cross-correction before taking norms, so the
transported secant-residual bucket and the projected current-error bucket can be bounded
separately. -/
private theorem crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  change
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde)
  have hProj :
      Matrix.toEuclideanLin Q.transpose δ =
        Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
          Matrix.toEuclideanLin (Q.transpose * E) sTilde := by
    -- Split `Qᵀ δ` first so the residual and projected-error pieces stay separate in the later
    -- norm bounds.
    simpa [E, Q, a, δ] using
      projectedModelResidual_through_projector_split_local Btilde sTilde yTilde
  have hRankOneSub :
      q⁻¹ • Matrix.vecMulVec a
          (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
            Matrix.toEuclideanLin (Q.transpose * E) sTilde) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    ring
  calc
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)
        =
      q⁻¹ • Matrix.vecMulVec a
          (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) -
            Matrix.toEuclideanLin (Q.transpose * E) sTilde) := by
              rw [hProj]
    _ =
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) sTilde) :=
      hRankOneSub

/-- Helper for Theorem 5 4 15: when the weighted defect is symmetric, the transpose-side
projected action is literally the transpose action of the stable right-projector core `E * Q`. -/
private theorem projectedErrorAction_eq_rowAction_on_projectedCore_local
    {Q E : MatrixN} {s : Point}
    (hEsymm : E.IsSymm) :
    Matrix.toEuclideanLin (Q.transpose * E) s =
      Matrix.toEuclideanLin (E * Q).transpose s := by
  -- Rewrite the transpose-side spelling once so later bounds can stay on the stable `E * Q`
  -- core rather than chasing `Qᵀ * E`.
  have hMat : Q.transpose * E = (E * Q).transpose := by
    simp [Matrix.transpose_mul, hEsymm.eq]
  simpa [hMat] using congrArg (fun M : MatrixN ↦ Matrix.toEuclideanLin M s) hMat

/-- Helper for Theorem 5 4 15: once the transpose-side weighted defect action is rewritten
in the stable `E * Q` spelling, the projected-error-action bucket is exactly left multiplication
of the same core by the rank-one factor `q⁻¹ a sᵀ`. -/
private theorem projectedErrorAction_eq_leftProjector_mul_projectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s) =
      (q⁻¹ • Matrix.vecMulVec a s) * (E * Q) := by
  -- Route correction: rewrite the transpose-side action onto the stable core before using the
  -- outer-product multiplication identity.
  rw [projectedErrorAction_eq_rowAction_on_projectedCore_local (Q := Q) (E := E) (s := s) hEsymm]
  have hVec :
      Matrix.toEuclideanLin (E * Q).transpose s = WithLp.toLp 2 (Matrix.vecMul s.ofLp (E * Q)) := by
    apply WithLp.ofLp_injective
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
      (Matrix.vecMul_transpose (E * Q).transpose s.ofLp).symm
  calc
    q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (E * Q).transpose s)
        = q⁻¹ • (Matrix.vecMulVec a s * (E * Q)) := by
            rw [hVec, Matrix.vecMulVec_mul]
    _ = (q⁻¹ • Matrix.vecMulVec a s) * (E * Q) := by
          simp

/-- Helper for Theorem 5 4 15: after rewriting the mixed cross correction through the projected
model residual `δ = ỹ - B̃ s̃`, the unstable block is recoupled back to the exact
`E * Q + q⁻¹ • a (Qᵀ δ)ᵀ` normal form. -/
private theorem coupledDefect_normalForm_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) =
      E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hEsymm : E.IsSymm := by
    -- The weighted defect inherits symmetry from the frozen weighted Hessian stage once and for
    -- all.
    change (Btilde - 1).transpose = Btilde - 1
    simp [Matrix.transpose_sub, hBtilde.eq]
  have hCrossRewrite :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) := by
    -- Split `Qᵀ δ` into the transported secant residual and projected-error piece, then move the
    -- latter back into the stable `E * Q` spelling.
    rw [crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local Btilde sTilde yTilde]
    rw [projectedErrorAction_eq_leftProjector_mul_projectedCore_local
      (Q := Q) (E := E) (a := a) (s := sTilde) (q := q) hEsymm]
  -- Reassemble the unstable block after the exact recoupling so the later norm estimate can stay
  -- on the coupled `Qᵀ δ` normal form.
  calc
    ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)))
        =
      E * Q +
        (q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) := by
            -- Expand the left projector once so both sides share the same additive normal form.
            rw [Matrix.sub_mul, Matrix.one_mul]
            abel_nf
    _ =
      E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
        rw [hCrossRewrite]

/-- Helper for Theorem 5 4 15: the recoupled unstable block is exactly the explicit
rank-one-difference core `E + ρ⁻¹ • s̃ ỹᵀ - q⁻¹ • a aᵀ`. -/
private theorem dfpStoppingCoupledCore_eq_explicitRankOneDifference_local
    (Btilde : MatrixN)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
      E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hProjResidual :
      Matrix.toEuclideanLin Q.transpose δ = (q * ρ⁻¹) • yTilde - a := by
    -- Normalize the projected model residual once so the remaining identity is purely algebraic
    -- in the frozen `(E, a, δ, ρ, q, Q)` spelling.
    simpa [a, δ, ρ, q, Q] using
      projectedModelResidual_eq_scaledSecant_minus_action_local Btilde sTilde yTilde hρ
  have hCore :
      E * Q = E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde := by
    -- Expand the right projector only once so the later cancellation happens at rank-one level.
    ext i j
    simp [Q, Matrix.mul_add, Matrix.mul_vecMulVec, Matrix.vecMulVec_apply,
      Matrix.toEuclideanLin, Matrix.toLpLin_apply, sub_eq_add_neg]
  have hErrorApply :
      Matrix.toEuclideanLin E sTilde = a - sTilde := by
    -- Rewrite the current weighted defect action as the weighted model action minus the original
    -- step.
    simpa [E, a, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
  have hCross :
      q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) =
        ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a := by
    -- Pull the scalar `q / ρ` out of the rank-one factor and cancel the duplicated `q`.
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
    field_simp [hq]
  calc
    E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)
        = E * Q + q⁻¹ • Matrix.vecMulVec a ((q * ρ⁻¹) • yTilde - a) := by
            rw [hProjResidual]
    _ = (E - ρ⁻¹ • Matrix.vecMulVec (Matrix.toEuclideanLin E sTilde) yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
            rw [hCore, hCross]
    _ = (E - ρ⁻¹ • Matrix.vecMulVec (a - sTilde) yTilde) +
          (ρ⁻¹ • Matrix.vecMulVec a yTilde - q⁻¹ • Matrix.vecMulVec a a) := by
            rw [hErrorApply]
    _ = E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
            ext i j
            simp [Matrix.vecMulVec_apply, sub_eq_add_neg]
            ring

/-- Helper for Theorem 5 4 15: the projected-error-action bucket is controlled by the
right-projector core norm once the outer-product factor and the transpose-side action are bounded
separately. -/
private theorem projectedErrorAction_norm_le_scaledProjectedCore_local
    {Q E : MatrixN} {a s : Point} {q : ℝ}
    (hEsymm : E.IsSymm) :
    ‖q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s)‖ ≤
      |q|⁻¹ * ‖a‖ * dfpFrobeniusNorm (E * Q) * ‖s‖ := by
  have hScaledRankOne :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s) =
        Matrix.vecMulVec ((q⁻¹ : ℝ) • a) (Matrix.toEuclideanLin (Q.transpose * E) s) := by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_assoc]
  calc
    ‖q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin (Q.transpose * E) s)‖
        = ‖Matrix.vecMulVec ((q⁻¹ : ℝ) • a) (Matrix.toEuclideanLin (Q.transpose * E) s)‖ := by
            rw [hScaledRankOne]
    _ ≤ ‖((q⁻¹ : ℝ) • a)‖ * ‖Matrix.toEuclideanLin (Q.transpose * E) s‖ := by
          exact vecMulVec_opNorm_le_mul_local ((q⁻¹ : ℝ) • a)
            (Matrix.toEuclideanLin (Q.transpose * E) s)
    _ ≤ ‖((q⁻¹ : ℝ) • a)‖ * (dfpFrobeniusNorm (E * Q) * ‖s‖) := by
          exact mul_le_mul_of_nonneg_left
            (leftProjectedAction_norm_le_projectedCore_local (Q := Q) (E := E) (u := s) hEsymm)
            (norm_nonneg _)
    _ = |q|⁻¹ * ‖a‖ * dfpFrobeniusNorm (E * Q) * ‖s‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring_nf

/-- Helper for Theorem 5 4 15: after splitting the mixed cross correction into the
transported secant-residual bucket and the projected current-error bucket, the latter can be
recombined exactly with the stable right-projector core. -/
private theorem bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local
    (Btilde : MatrixN) (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
        (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hEsymm : E.IsSymm := by
    -- The current weighted defect inherits symmetry from the frozen weighted Hessian stage.
    change (Btilde - 1).transpose = Btilde - 1
    simp [Matrix.transpose_sub, hBtilde.eq]
  have hSplit :
      q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
        q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
          (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) := by
    -- Rewrite the mixed correction through the secant residual and then move the projected
    -- current-error term back into the stable `E * Q` core.
    rw [crossCorrection_eq_projectedResidualMinus_projectedErrorAction_local Btilde sTilde yTilde]
    rw [projectedErrorAction_eq_leftProjector_mul_projectedCore_local
      (Q := Q) (E := E) (a := a) (s := sTilde) (q := q) hEsymm]
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        = E * Q +
            ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
              -- First expose the stable right-projector core and the mixed correction bundle.
              simpa [E, a, δ, ρ, q, Q] using
                bfgsDefect_eq_projectorCore_add_crossCorrection_local
                  Btilde hBtilde sTilde yTilde hρ hq
    _ = E * Q +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)) -
            (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) := by
            rw [hSplit]
    _ =
        (E * Q - (q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q)) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
            abel_nf
    _ = (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
            congr 1
            symm
            simpa [Matrix.sub_mul, Matrix.one_mul]

/-- Helper for Theorem 5 4 15: the transpose-side projector sends the pure secant
residual `ỹ - s̃` to the explicit curvature-scaled secant combination
`((‖s̃‖² / ρ) • ỹ) - s̃`, where `ρ = s̃ᵀ ỹ`. -/
private theorem projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0) :
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    Matrix.toEuclideanLin Q.transpose (yTilde - sTilde) =
      ((‖sTilde‖ ^ (2 : ℕ) / ρ) • yTilde) - sTilde := by
  dsimp
  have hsSq :
      dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  -- Expand the frozen projector `Qᵀ` once and then collect the scalar secant-curvature terms.
  apply WithLp.ofLp_injective
  ext i
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.transpose_sub, Matrix.transpose_smul,
    Matrix.transpose_vecMulVec, Matrix.vecMulVec_mulVec, dotProduct_sub, hsSq]
  field_simp [hρ]
  ring

/-- Helper for Theorem 5 4 15: on the one-third secant range, the normalized projector
residual `Qᵀ (ỹ - s̃)` is already `O(βₖ ‖s̃‖)` with a coarse universal constant `3`. -/
private theorem projectedSecantResidual_norm_le_three_mul_beta_step_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hρ : 0 < dotProduct sTilde yTilde) :
    let ρ : ℝ := dotProduct sTilde yTilde
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    ‖Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)‖ ≤ (3 : ℝ) * βk * ‖sTilde‖ := by
  dsimp
  rcases weightedSecantCurvatureBounds_local hβk hres hsTilde with
    ⟨hCurvLower, _hCurvNe, _hyNorm⟩
  have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
  have hCoeffLe :
      ‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde ≤ (1 - βk)⁻¹ := by
    have h1mb_pos : 0 < 1 - βk := by
      nlinarith [hβk.2]
    have hMain :
        ‖sTilde‖ ^ (2 : ℕ) ≤ dotProduct sTilde yTilde / (1 - βk) := by
      exact (le_div_iff₀ h1mb_pos).2 (by
        simpa [mul_comm, mul_left_comm, mul_assoc] using hCurvLower)
    have hMain' :
        ‖sTilde‖ ^ (2 : ℕ) ≤ (1 - βk)⁻¹ * dotProduct sTilde yTilde := by
      simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hMain
    exact (div_le_iff₀ hρ).2 hMain'
  have hFirstCore :
      (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ ≤
        (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
    calc
      (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖
          ≤ (1 - βk)⁻¹ * ‖yTilde - sTilde‖ := by
              exact mul_le_mul_of_nonneg_right hCoeffLe (norm_nonneg _)
      _ = ((1 - βk)⁻¹ * (‖yTilde - sTilde‖ / ‖sTilde‖)) * ‖sTilde‖ := by
            field_simp [hsNorm_pos.ne']
      _ ≤ ((3 / 2 : ℝ) * βk) * ‖sTilde‖ := by
            exact mul_le_mul_of_nonneg_right
              (weightedResidualCoefficient_le_threeHalves_mul_beta_local hβk hres hsTilde)
              (norm_nonneg _)
      _ = (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
            ring
  have hCoeffResidual :
      |(‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1| * ‖sTilde‖ ≤
        (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ := by
    have hRewrite :
        (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1 =
          dotProduct sTilde (sTilde - yTilde) / dotProduct sTilde yTilde := by
      have hsSq :
          dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
        simpa [dotProduct, pow_two] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
      rw [← hsSq, dotProduct_sub]
      field_simp [hρ.ne']
    have hDotAbs :
        |dotProduct sTilde (sTilde - yTilde)| ≤ ‖sTilde‖ * ‖yTilde - sTilde‖ := by
      have hDotAbs' :
          |dotProduct sTilde (sTilde - yTilde)| ≤ ‖sTilde‖ * ‖sTilde - yTilde‖ := by
        simpa [EuclideanSpace.inner_eq_star_dotProduct, Real.norm_eq_abs, dotProduct_comm] using
          (abs_real_inner_le_norm sTilde (sTilde - yTilde))
      simpa [norm_sub_rev] using hDotAbs'
    have hBase :
        |dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖ ≤
          ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
      calc
        |dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖
            ≤ (‖sTilde‖ * ‖yTilde - sTilde‖) * ‖sTilde‖ := by
                exact mul_le_mul_of_nonneg_right hDotAbs (norm_nonneg _)
        _ = ‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖ := by
              ring
    rw [hRewrite, abs_div, abs_of_pos hρ]
    calc
      |dotProduct sTilde (sTilde - yTilde)| / dotProduct sTilde yTilde * ‖sTilde‖
          = (|dotProduct sTilde (sTilde - yTilde)| * ‖sTilde‖) / dotProduct sTilde yTilde := by
              field_simp [hρ.ne']
      _ ≤ (‖sTilde‖ ^ (2 : ℕ) * ‖yTilde - sTilde‖) / dotProduct sTilde yTilde := by
            exact div_le_div_of_nonneg_right hBase hρ.le
      _ = (‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) * ‖yTilde - sTilde‖ := by
            field_simp [hρ.ne']
  have hSecantSplit :
      ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde =
        ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde)) +
          (((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde) := by
    ext i
    simp
    ring
  calc
    ‖Matrix.toEuclideanLin
        (1 - (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec sTilde yTilde).transpose
        (yTilde - sTilde)‖
        =
      ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde‖ := by
            rw [projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
              sTilde yTilde hρ.ne']
    _ =
      ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde)) +
          (((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde)‖ := by
            rw [hSecantSplit]
    _ ≤ ‖((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • (yTilde - sTilde))‖ +
          ‖(((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) - 1) • sTilde)‖ := by
            exact norm_add_le _ _
    _ ≤ (3 / 2 : ℝ) * βk * ‖sTilde‖ + (3 / 2 : ℝ) * βk * ‖sTilde‖ := by
          gcongr
          · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
            exact hFirstCore
          · rw [norm_smul, Real.norm_eq_abs]
            exact hCoeffResidual.trans hFirstCore
    _ = (3 : ℝ) * βk * ‖sTilde‖ := by
          ring

/-- Helper for Theorem 5 4 15: the explicit secant-residual cross bucket
`ρ⁻¹ (ỹ - s̃) ỹᵀ` is already `O(βₖ)` once the one-third curvature lower bound and the coarse
size estimate for `ỹ` are available. -/
private theorem weightedResidualCrossBucketBound_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hcurv : 0 < dotProduct sTilde yTilde) :
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤ 2 * βk := by
  let r : Point := yTilde - sTilde
  let ρ : ℝ := dotProduct sTilde yTilde
  rcases weightedSecantCurvatureBounds_local hβk hres hsTilde with
    ⟨hcurvLower, _hρne, hyNorm⟩
  have hrBound : ‖r‖ ≤ βk * ‖sTilde‖ := by
    simpa [r] using hres
  have hScaledRankOne :
      ρ⁻¹ • Matrix.vecMulVec r yTilde = Matrix.vecMulVec ((ρ⁻¹ : ℝ) • r) yTilde := by
    ext i j
    simp [r, ρ, Matrix.vecMulVec_apply, mul_assoc]
  have hRaw :
      ‖ρ⁻¹ • Matrix.vecMulVec r yTilde‖ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖yTilde‖ := by
    rw [hScaledRankOne]
    exact vecMulVec_opNorm_le_mul_local ((ρ⁻¹ : ℝ) • r) yTilde
  have hNormSqNonneg : 0 ≤ ‖sTilde‖ ^ (2 : ℕ) := by
    positivity
  have hProdLeCurv :
      ‖r‖ * ‖yTilde‖ ≤ (2 * βk) * dotProduct sTilde yTilde := by
    have hStepPair :
        ‖r‖ * ‖yTilde‖ ≤ (βk * (1 + βk)) * ‖sTilde‖ ^ (2 : ℕ) := by
      have hmul :
          ‖r‖ * ‖yTilde‖ ≤ (βk * ‖sTilde‖) * ((1 + βk) * ‖sTilde‖) := by
        exact mul_le_mul hrBound hyNorm (norm_nonneg _) (mul_nonneg hβk.1 (norm_nonneg _))
      simpa [pow_two, mul_assoc, mul_left_comm, mul_comm] using hmul
    have hCoef :
        βk * (1 + βk) ≤ (2 * βk) * (1 - βk) := by
      nlinarith [hβk.1, hβk.2]
    calc
      ‖r‖ * ‖yTilde‖ ≤ (βk * (1 + βk)) * ‖sTilde‖ ^ (2 : ℕ) := hStepPair
      _ ≤ ((2 * βk) * (1 - βk)) * ‖sTilde‖ ^ (2 : ℕ) := by
            exact mul_le_mul_of_nonneg_right hCoef hNormSqNonneg
      _ = (2 * βk) * ((1 - βk) * ‖sTilde‖ ^ (2 : ℕ)) := by ring
      _ ≤ (2 * βk) * dotProduct sTilde yTilde := by
            have hβ_nonneg : 0 ≤ 2 * βk := by nlinarith [hβk.1]
            gcongr
  -- Divide by the positive curvature denominator only after all residual-size bounds have been
  -- collected in the numerator.
  calc
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖
        = ‖ρ⁻¹ • Matrix.vecMulVec r yTilde‖ := by
            simp [r, ρ]
    _ ≤ ‖(ρ⁻¹ : ℝ) • r‖ * ‖yTilde‖ := hRaw
    _ = |ρ|⁻¹ * (‖r‖ * ‖yTilde‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_inv]
          ring
    _ = (‖r‖ * ‖yTilde‖) / dotProduct sTilde yTilde := by
          rw [show ρ = dotProduct sTilde yTilde by rfl, abs_of_pos hcurv]
          field_simp [hcurv.ne']
    _ ≤ 2 * βk := by
          exact (div_le_iff₀ hcurv).2 hProdLeCurv

/-- Helper for Theorem 5 4 15: on the common curvature ball, the DFP secant residual is exactly
the local Taylor remainder for `gradient f` around the frozen Hessian `dfpReferenceHessian h`. -/
private theorem dfpStoppingActiveSecantResidualBound
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρle : ρ ≤ h.ε)
    {x : Point} {B : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ) :
    ‖gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x -
        (Matrix.toEuclideanLin
          (dfpReferenceHessian h)
          (quasiNewtonNextIterate (gradient f) x B - x))‖ ≤
      h.γ *
        (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
          ‖quasiNewtonNextIterate (gradient f) x B - x‖ := by
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    dfpGradientLocalConvergenceAssumptions h
  have hDF :
      (fderiv ℝ (gradient f) h.xStar : Point →ₗ[ℝ] Point) =
        Matrix.toEuclideanLin (dfpReferenceHessian h) := by
    -- Rewrite the frozen derivative once into the matrix owner used throughout the DFP file.
    rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
    exact
      congrArg
        (fun T : Operator ↦ (T : Point →ₗ[ℝ] Point))
        (dfpReferenceHessian_fderivGradient h).symm
  have hLocal_xStar : hLocal.xStar = h.xStar := rfl
  have hLocal_gamma : hLocal.gamma = h.γ := rfl
  -- The nonlinear secant defect is exactly the remainder term from Theorem 5.4.3.
  have hrem :=
    linearizationRemainder_le_errorControl
      (gradient f)
      hLocal
      (Metric.ball_subset_ball hρle hxnext)
      (Metric.ball_subset_ball hρle hx)
  have hrem' :
      ‖gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x -
            ((fderiv ℝ (gradient f) h.xStar)
              (quasiNewtonNextIterate (gradient f) x B - x))‖ ≤
        max h.γ 0 *
          (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
            ‖quasiNewtonNextIterate (gradient f) x B - x‖ := by
    simpa [hLocal_xStar, hLocal_gamma] using hrem
  have hmax : max h.γ 0 = h.γ := max_eq_left h.gamma_nonneg
  have hrem'' :
      ‖gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x -
            ((fderiv ℝ (gradient f) h.xStar)
              (quasiNewtonNextIterate (gradient f) x B - x))‖ ≤
        h.γ *
          (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
            ‖quasiNewtonNextIterate (gradient f) x B - x‖ := by
    simpa [hmax] using hrem'
  -- Rewrite the local owner parameters and the frozen derivative in one pass so the remainder
  -- estimate matches the matrix-owner statement used in this file.
  have hDFapply :
      (fderiv ℝ (gradient f) h.xStar)
          (quasiNewtonNextIterate (gradient f) x B - x) =
        Matrix.toEuclideanLin
          (dfpReferenceHessian h)
          (quasiNewtonNextIterate (gradient f) x B - x) := by
    simpa using
      congrArg
        (fun T : Point →ₗ[ℝ] Point ↦
          T (quasiNewtonNextIterate (gradient f) x B - x))
        hDF
  simpa [hDFapply] using hrem''

/-- Helper for Theorem 5 4 15: on the common curvature ball, the frozen Hessian secant defect is
already controlled by the exact local error size `dfpSigma x xNext h.xStar`. -/
private theorem dfpStoppingFrozenSecantPerturbation_exact_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρle : ρ ≤ h.ε)
    {x xNext : Point}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : xNext ∈ Metric.ball h.xStar ρ) :
    ‖(gradient f xNext - gradient f x) -
        Matrix.toEuclideanLin (dfpReferenceHessian h) (xNext - x)‖ ≤
      h.γ * dfpSigma x xNext h.xStar * ‖xNext - x‖ := by
  let sigma : ℝ := dfpSigma x xNext h.xStar
  have hxε : x ∈ Metric.ball h.xStar h.ε := by
    exact lt_of_lt_of_le hx hρle
  have hxnextε : xNext ∈ Metric.ball h.xStar h.ε := by
    exact lt_of_lt_of_le hxnext hρle
  have hxD : x ∈ D := h.ball_subset_domain hxε
  have hxnextD : xNext ∈ D := h.ball_subset_domain hxnextε
  have hGateaux :
      ∀ z ∈ D,
        IsGateauxDerivativeWithinAt ℝ D (gradient f) z
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f z)) := by
    intro z hz d
    have hC2z : ContDiffAt ℝ 2 f z := by
      -- The standing `C²` assumption upgrades the gradient to the exact Hessian derivative.
      exact h.contDiffOn.contDiffAt (h.open_domain.mem_nhds hz)
    exact
      ((gradientHasFDerivAt_quasiNewtonHessianMatrix (f := f) (x := z) hC2z).hasLineDerivAt d)
        |>.hasLineDerivWithinAt D
  have hbound :
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f (x + t • (xNext - x)))) -
            ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
              (quasiNewtonHessianMatrix f h.xStar))‖ ≤
          h.γ * sigma := by
    intro t ht
    have ht_nonneg : 0 ≤ t := ht.1
    have ht_le_one : t ≤ 1 := ht.2
    have hseg_eq :
        x + t • (xNext - x) - h.xStar =
          (1 - t) • (x - h.xStar) + t • (xNext - h.xStar) := by
      ext i
      simp
      ring
    have hseg_dist :
        ‖x + t • (xNext - x) - h.xStar‖ ≤ sigma := by
      -- The secant segment stays inside the `σ`-ball around the stationary point.
      calc
        ‖x + t • (xNext - x) - h.xStar‖
            = ‖(1 - t) • (x - h.xStar) + t • (xNext - h.xStar)‖ := by
                rw [hseg_eq]
        _ ≤ ‖(1 - t) • (x - h.xStar)‖ + ‖t • (xNext - h.xStar)‖ := norm_add_le _ _
        _ = (1 - t) * ‖x - h.xStar‖ + t * ‖xNext - h.xStar‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (sub_nonneg.mpr ht_le_one), abs_of_nonneg ht_nonneg]
        _ ≤ (1 - t) * sigma + t * sigma := by
              gcongr
              exact le_max_left _ _
              exact le_max_right _ _
        _ = sigma := by ring
    have hseg_mem_ball : x + t • (xNext - x) ∈ Metric.ball h.xStar h.ε := by
      have hsigma_lt_rho : sigma < ρ := by
        dsimp [sigma, dfpSigma]
        exact max_lt_iff.mpr ⟨hx, hxnext⟩
      have hseg_lt_ε :
          ‖x + t • (xNext - x) - h.xStar‖ < h.ε := by
        exact lt_of_le_of_lt hseg_dist (lt_of_lt_of_le hsigma_lt_rho hρle)
      simpa [Metric.mem_ball, dist_eq_norm] using hseg_lt_ε
    -- The Hessian field stays within `γ * σ` of the frozen Hessian along the whole secant
    -- segment.
    calc
      ‖((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f (x + t • (xNext - x)))) -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (quasiNewtonHessianMatrix f h.xStar))‖
          =
        ‖quasiNewtonHessianMatrix f (x + t • (xNext - x)) -
            quasiNewtonHessianMatrix f h.xStar‖ := by
              simpa [map_sub] using
                Matrix.l2_opNorm_toEuclideanCLM
                  (quasiNewtonHessianMatrix f (x + t • (xNext - x)) -
                    quasiNewtonHessianMatrix f h.xStar)
      _ ≤ h.γ * ‖x + t • (xNext - x) - h.xStar‖ := by
            simpa [norm_sub_rev] using
              h.hessian_lipschitz
                h.xStar
                (x + t • (xNext - x))
                h.xStar_mem_ball
                hseg_mem_ball
      _ ≤ h.γ * sigma := by
            gcongr
  have hSecant :=
    norm_image_sub_sub_le_of_segment_fderiv_deviation_bound
      (gradient f)
      (fun z ↦
        (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
          (quasiNewtonHessianMatrix f z))
      h.convex_domain
      hGateaux
      hbound
      hxnextD
      hxD
  -- Apply the exact segment remainder bound to the secant from `x` to `xNext`.
  calc
    ‖(gradient f xNext - gradient f x) -
        Matrix.toEuclideanLin (dfpReferenceHessian h) (xNext - x)‖
        =
      ‖gradient f xNext - gradient f x -
          ((Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point)
            (dfpReferenceHessian h)) (xNext - x)‖ := by
            rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
            rfl
    _ ≤ h.γ * sigma * ‖xNext - x‖ := hSecant

/-- Helper for Theorem 5 4 15: on one active stopping-aware stage inside the common curvature
ball, the weighted secant residual has the exact `dfpSigma` coefficient required by the
projector-side one-third estimates. -/
private theorem dfpStoppingExactSigmaSecantBound_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρle : ρ ≤ h.ε)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    {x xNext : Point}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : xNext ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let sTilde : Point := Matrix.toEuclideanLin S (xNext - x)
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ (gradient f xNext - gradient f x)
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar
    ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set sTilde : Point := Matrix.toEuclideanLin S (xNext - x)
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ (gradient f xNext - gradient f x)
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar
  have hBetaIcc : βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    simpa [Gstar, S, βk] using hOneThirdBall x xNext hx hxnext
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite, so its square root is invertible.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square-root weight is invertible on the same positive-definite surface.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSq : S * S = Gstar := by
    -- Squaring the chosen square root returns the frozen Hessian.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hWeightedStep :
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin Gstar (xNext - x)) = sTilde := by
    have hMat : S⁻¹ * Gstar = S := by
      calc
        S⁻¹ * Gstar = S⁻¹ * (S * S) := by rw [hSq]
        _ = (S⁻¹ * S) * S := by simp [Matrix.mul_assoc]
        _ = (1 : MatrixN) * S := by rw [Matrix.nonsing_inv_mul S hSdet]
        _ = S := by simp
    calc
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin Gstar (xNext - x))
          = Matrix.toEuclideanLin (S⁻¹ * Gstar) (xNext - x) := by
              rw [QuasiNewton.toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin S (xNext - x) := by rw [hMat]
      _ = sTilde := by rfl
  have hRecover :
      Matrix.toEuclideanLin S⁻¹ sTilde = xNext - x := by
    -- Applying the inverse square-root weight recovers the raw secant step.
    calc
      Matrix.toEuclideanLin S⁻¹ sTilde
          = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (xNext - x)) := by
              rfl
      _ = Matrix.toEuclideanLin (S⁻¹ * S) (xNext - x) := by
            rw [QuasiNewton.toEuclideanLin_mul_apply]
      _ = xNext - x := by
            rw [Matrix.nonsing_inv_mul S hSdet]
            simp
  have hStepNorm :
      ‖xNext - x‖ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
    -- The recovered step only pays the operator norm of the inverse square root.
    calc
      ‖xNext - x‖ = ‖Matrix.toEuclideanLin S⁻¹ sTilde‖ := by rw [hRecover]
      _ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S⁻¹ sTilde
  have hResidual :
      ‖(gradient f xNext - gradient f x) -
          Matrix.toEuclideanLin Gstar (xNext - x)‖ ≤
        h.γ * dfpSigma x xNext h.xStar * ‖xNext - x‖ := by
    simpa [Gstar] using
      dfpStoppingFrozenSecantPerturbation_exact_local h hρle hx hxnext
  have hDiff :
      yTilde - sTilde =
        Matrix.toEuclideanLin S⁻¹
          ((gradient f xNext - gradient f x) -
            Matrix.toEuclideanLin Gstar (xNext - x)) := by
    -- Rewrite the weighted secant defect as the inverse-weight transport of the frozen residual.
    calc
      yTilde - sTilde
          = Matrix.toEuclideanLin S⁻¹ (gradient f xNext - gradient f x) -
              Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin Gstar (xNext - x)) := by
                -- Rewrite only the weighted-step term so the remaining residual stays untouched.
                simpa [yTilde] using
                  (congrArg
                    (fun z : Point ↦
                      Matrix.toEuclideanLin S⁻¹ (gradient f xNext - gradient f x) - z)
                    hWeightedStep).symm
      _ = Matrix.toEuclideanLin S⁻¹
            ((gradient f xNext - gradient f x) -
              Matrix.toEuclideanLin Gstar (xNext - x)) := by
            simpa using
              ((Matrix.toEuclideanLin S⁻¹).map_sub
                (gradient f xNext - gradient f x)
                (Matrix.toEuclideanLin Gstar (xNext - x))).symm
  have hMain :
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    have hSInvNonneg : 0 ≤ ‖(S⁻¹ : MatrixN)‖ := by
      rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
      simpa using (Matrix.toEuclideanCLM (S⁻¹ : MatrixN)).opNorm_nonneg
    have hσ_nonneg : 0 ≤ dfpSigma x xNext h.xStar := by
      dsimp [dfpSigma]
      positivity
    -- Transport the exact frozen-Hessian secant bound through `S⁻¹` and then rewrite the step
    -- norm through the weighted step.
    calc
      ‖yTilde - sTilde‖
          = ‖Matrix.toEuclideanLin S⁻¹
              ((gradient f xNext - gradient f x) -
                Matrix.toEuclideanLin Gstar (xNext - x))‖ := by
              rw [hDiff]
      _ ≤ ‖S⁻¹‖ *
            ‖(gradient f xNext - gradient f x) -
                Matrix.toEuclideanLin Gstar (xNext - x)‖ := by
            simpa [Matrix.toEuclideanLin_apply] using
              Matrix.l2_opNorm_mulVec
                S⁻¹
                ((gradient f xNext - gradient f x) -
                  Matrix.toEuclideanLin Gstar (xNext - x))
      _ ≤ ‖S⁻¹‖ * (h.γ * dfpSigma x xNext h.xStar * ‖xNext - x‖) := by
            exact mul_le_mul_of_nonneg_left hResidual hSInvNonneg
      _ ≤ ‖S⁻¹‖ * (h.γ * dfpSigma x xNext h.xStar * (‖S⁻¹‖ * ‖sTilde‖)) := by
            have hcoef_nonneg : 0 ≤ h.γ * dfpSigma x xNext h.xStar := by
              exact mul_nonneg h.gamma_nonneg hσ_nonneg
            exact
              mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hStepNorm hcoef_nonneg)
                hSInvNonneg
      _ = βk * ‖sTilde‖ := by
            dsimp [βk]
            ring
  exact ⟨hMain, hBetaIcc⟩

/-- Helper for Theorem 5 4 15: on the common curvature ball, one active stopping-aware stage
already satisfies the weighted secant residual estimate in the explicit Taylor-remainder normal
form carried by the current file. -/
private theorem dfpStoppingActiveWeightedResidual_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hρle : ρ ≤ h.ε)
    {x : Point} {B : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let s : Point := quasiNewtonNextIterate (gradient f) x B - x
    let y : Point := gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ y
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ *
      (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖)
    ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set s : Point := quasiNewtonNextIterate (gradient f) x B - x
  set y : Point := gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ y
  let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ *
    (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖)
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite, so its square root is invertible.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- The fixed square root of the frozen Hessian is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  have hSq : S * S = Gstar := by
    -- The chosen square root squares back to the frozen Hessian.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hWeightedStep :
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin Gstar s) = sTilde := by
    -- Collapse the frozen-Hessian action through `S⁻¹ * Gstar = S`.
    have hMat : S⁻¹ * Gstar = S := by
      calc
        S⁻¹ * Gstar = S⁻¹ * (S * S) := by rw [hSq]
        _ = (S⁻¹ * S) * S := by simp [Matrix.mul_assoc]
        _ = (1 : MatrixN) * S := by rw [Matrix.nonsing_inv_mul S hSdet]
        _ = S := by simp
    calc
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin Gstar s)
          = Matrix.toEuclideanLin (S⁻¹ * Gstar) s := by
              rw [QuasiNewton.toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin S s := by
            rw [hMat]
      _ = sTilde := by rfl
  have hRecover :
      Matrix.toEuclideanLin S⁻¹ sTilde = s := by
    -- Applying the inverse weight to the weighted step returns the original realized step.
    calc
      Matrix.toEuclideanLin S⁻¹ sTilde
          = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s) := by
              rfl
      _ = Matrix.toEuclideanLin (S⁻¹ * S) s := by
            rw [QuasiNewton.toEuclideanLin_mul_apply]
      _ = s := by
            rw [Matrix.nonsing_inv_mul S hSdet]
            simp
  have hStepNorm :
      ‖s‖ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
    -- The inverse square-root contributes only its operator norm to the recovered step.
    calc
      ‖s‖ = ‖Matrix.toEuclideanLin S⁻¹ sTilde‖ := by rw [hRecover]
      _ ≤ ‖S⁻¹‖ * ‖sTilde‖ := by
            simpa [Matrix.toEuclideanLin_apply] using Matrix.l2_opNorm_mulVec S⁻¹ sTilde
  have hResidual :
      ‖y - Matrix.toEuclideanLin Gstar s‖ ≤
        h.γ *
          (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
            ‖s‖ := by
    -- The transported secant defect is exactly the local Taylor remainder from the active step.
    simpa [Gstar, s, y] using
      dfpStoppingActiveSecantResidualBound h hρle hx hxnext
  have hγ_nonneg : 0 ≤ h.γ := h.gamma_nonneg
  have hDiff :
      yTilde - sTilde =
        Matrix.toEuclideanLin S⁻¹ (y - Matrix.toEuclideanLin Gstar s) := by
    -- Rewrite `ỹ - s̃` as the inverse-weight transport of the frozen secant residual.
    calc
      yTilde - sTilde
          = Matrix.toEuclideanLin S⁻¹ y - Matrix.toEuclideanLin S⁻¹
              (Matrix.toEuclideanLin Gstar s) := by
                simp [yTilde, hWeightedStep]
      _ = Matrix.toEuclideanLin S⁻¹ (y - Matrix.toEuclideanLin Gstar s) := by
            simpa using
              ((Matrix.toEuclideanLin S⁻¹).map_sub y (Matrix.toEuclideanLin Gstar s)).symm
  have hSInvNonneg : 0 ≤ ‖(S⁻¹ : MatrixN)‖ := by
    rw [← Matrix.l2_opNorm_toEuclideanCLM (S⁻¹ : MatrixN)]
    simpa using (Matrix.toEuclideanCLM (S⁻¹ : MatrixN)).opNorm_nonneg
  have hMain :
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ := by
    -- First bound the transported residual by the inverse-weight norm, then spend the common
    -- Taylor remainder estimate and the recovered-step norm bound.
    calc
      ‖yTilde - sTilde‖
          = ‖Matrix.toEuclideanLin S⁻¹ (y - Matrix.toEuclideanLin Gstar s)‖ := by
              rw [hDiff]
      _ ≤ ‖S⁻¹‖ * ‖y - Matrix.toEuclideanLin Gstar s‖ := by
            simpa [Matrix.toEuclideanLin_apply] using
              Matrix.l2_opNorm_mulVec S⁻¹ (y - Matrix.toEuclideanLin Gstar s)
      _ ≤ ‖S⁻¹‖ *
            (h.γ *
              (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
                ‖s‖) := by
              have hResidualScaled :
                  ‖S⁻¹‖ * ‖y - Matrix.toEuclideanLin Gstar s‖ ≤
                    ‖S⁻¹‖ *
                      (h.γ *
                        (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ +
                          2 * ‖x - h.xStar‖) *
                        ‖s‖) :=
                mul_le_mul_of_nonneg_left hResidual hSInvNonneg
              exact hResidualScaled
      _ ≤ ‖S⁻¹‖ *
            (h.γ *
              (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖) *
                (‖S⁻¹‖ * ‖sTilde‖)) := by
              have hsum_nonneg :
                  0 ≤ ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ + 2 * ‖x - h.xStar‖ := by
                positivity
              have hinner_nonneg :
                  0 ≤
                    h.γ *
                      (‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ +
                        2 * ‖x - h.xStar‖) := by
                exact mul_nonneg hγ_nonneg hsum_nonneg
              exact mul_le_mul_of_nonneg_left
                (mul_le_mul_of_nonneg_left hStepNorm hinner_nonneg)
                hSInvNonneg
      _ = βk * ‖sTilde‖ := by
            dsimp [βk]
            ring
  exact hMain

/-- Helper for Theorem 5 4 15: on the active stopping-aware branch, positive definiteness of the
current transported Jacobian matrix propagates to the next transported matrix. -/
private theorem dfpStoppingActivePosDef_of_posDef
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ : ℝ}
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    {x : Point} {B Bnext : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hxnext : quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ)
    (hBpos : (operatorToMatrix B).PosDef)
    (hgrad : gradient f x ≠ 0)
    (hBnext : Bnext ∈ dfpStoppingUpdateFunction f x B) :
    (operatorToMatrix Bnext).PosDef := by
  have hBinv : B.IsInvertible := by
    -- Positive definiteness of the current transported matrix gives the operator inverse needed
    -- by the local curvature bridge.
    simpa using matrixToOperator_isInvertible_of_posDef (H := operatorToMatrix B) hBpos
  have hcurv :
      0 < dotProduct
        (quasiNewtonNextIterate (gradient f) x B - x)
        (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x) := by
    -- The common curvature witness applies to the realized active stopping-aware step.
    exact dfpStoppingActiveCurvaturePos h hcurvBall hx hxnext hBinv hgrad
  have hSymm : (operatorToMatrix B).IsSymm := by
    -- Positive definiteness provides the symmetry spelling expected by the DFP inverse-update API.
    simpa [Matrix.isHermitian_iff_isSymm] using hBpos.isHermitian
  have hUpdate :
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)) := by
    -- On the active branch, membership in the stopping-aware update set is the explicit
    -- transported DFP Hessian update.
    exact
      (mem_dfpStoppingUpdateFunction_of_gradient_ne_zero
        (f := f)
        (x := x)
        (B := B)
        (Bnext := Bnext)
        hgrad).1 hBnext
  -- Rewrite the next matrix through the active DFP update and apply the standard
  -- inverse-update positivity theorem on the realized secant data.
  rw [hUpdate, operatorToMatrix_matrixToOperator]
  rw [jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate,
    bfgsHessianUpdate_eq_dfpInverseUpdate_swapped_local
      (operatorToMatrix B)
      hSymm
      (quasiNewtonNextIterate (gradient f) x B - x)
      (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)]
  simpa [dotProduct_comm] using
    dfpInverseUpdate_posDef_of_posDef_of_curvature_local
      (H := operatorToMatrix B)
      hBpos
      (s := gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
      (y := quasiNewtonNextIterate (gradient f) x B - x)
      (by simpa [dotProduct_comm] using hcurv)

/-- Helper for Theorem 5 4 15: route correction. Despite its legacy name, the theorem-local
admissibility owner now stores the weighted coupled budget used by the live `σ`-support route.
Positive definiteness is propagated later from the seed and the active-stage transport lemmas
rather than being built into `domU` itself. -/
private def dfpStoppingPosDefCoupledDom_local
    (xStar : Point) (DFstar : Operator) (Γ0 ρ δc : ℝ) :
    Set (Point × Operator) :=
  {p |
    p.1 ∈ Metric.ball xStar ρ ∧
      dfpSqrtWeightedMatrixNorm
          (operatorToMatrix DFstar)
          (operatorToMatrix p.2 - operatorToMatrix DFstar) +
        10 * Γ0 * ‖p.1 - xStar‖ ≤
      2 * δc}

/-- Helper for Theorem 5 4 15: the weighted theorem-local coupled budget transports to the public
stopping-aware Lyapunov box after one weighted-to-ambient norm conversion. -/
private theorem dfpStoppingPosDefCoupledDom_subset_lyapunovDom_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hΓ0 : 0 ≤ Γ0) :
    dfpStoppingPosDefCoupledDom_local
        h.xStar
        (fderiv ℝ (gradient f) h.xStar)
        Γ0
        ρ
        δc ⊆
      dfpStoppingLyapunovDom
        h.xStar
        (fderiv ℝ (gradient f) h.xStar)
        ρ
        (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc)) := by
  intro p hp
  have hRef :
      operatorToMatrix (fderiv ℝ (gradient f) h.xStar) = dfpReferenceHessian h := by
    -- Rewrite the frozen derivative once into the matrix owner used by the weighted defect.
    simpa [dfpReferenceHessian, hessianAt] using
      congrArg operatorToMatrix (toEuclideanCLM_quasiNewtonHessianMatrix f h.xStar).symm
  have hWeighted :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix p.2 - dfpReferenceHessian h) ≤
        2 * δc := by
    -- Drop the nonnegative point contribution from the weighted coupled budget.
    simpa [hRef] using
      (show
        dfpSqrtWeightedMatrixNorm
            (operatorToMatrix (fderiv ℝ (gradient f) h.xStar))
            (operatorToMatrix p.2 -
              operatorToMatrix (fderiv ℝ (gradient f) h.xStar)) ≤
          2 * δc by
          nlinarith [hp.2, hΓ0, norm_nonneg (p.1 - h.xStar)])
  -- Spend the fixed square-root coefficient only once when moving from the weighted defect to
  -- the public operator tube.
  exact
    dfpStoppingWeightedTube_toLyapunovDom
      (h := h)
      (x := p.1)
      (B := p.2)
      (ρ := ρ)
      (M := 2 * δc)
      (δDom := ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc))
      hp.1
      hWeighted
      le_rfl

/-- Helper for Theorem 5 4 15: sufficiently small operator perturbations of the frozen Jacobian
enter the weighted theorem-local coupled domain and stay invertible. -/
private theorem dfpStoppingInitialPosDefCoupledSeed_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hΓ0 : 0 ≤ Γ0)
    (hρ_pos : 0 < ρ)
    (hδc_pos : 0 < δc) :
    ∃ ε > 0, ∃ δ > 0, ∀ ⦃x0 : Point⦄ ⦃B0 : Operator⦄,
      ‖x0 - h.xStar‖ < ε →
      ‖B0 - fderiv ℝ (gradient f) h.xStar‖ < δ →
      (x0, B0) ∈
          dfpStoppingPosDefCoupledDom_local
            h.xStar
            (fderiv ℝ (gradient f) h.xStar)
            Γ0
            ρ
            δc ∧
        B0.IsInvertible := by
  let Gstar : MatrixN := dfpReferenceHessian h
  let weightCoeff : ℝ := ‖(CFC.sqrt Gstar)⁻¹‖ ^ (2 : ℕ)
  let ε : ℝ := min ρ (δc / (10 * Γ0 + 1))
  have hden_pos : 0 < 10 * Γ0 + 1 := by
    nlinarith
  have hε_pos : 0 < ε := by
    -- Keep the seed inside the chosen curvature ball and small enough that the point budget
    -- costs at most one extra `δc`.
    dsimp [ε]
    exact lt_min hρ_pos (div_pos hδc_pos hden_pos)
  rcases dfpStoppingInvertibleSeedRadius h with ⟨ρInv, hρInv_pos, hInvNear⟩
  let δ : ℝ := min ρInv (δc / (weightCoeff + 1))
  have hδ_pos : 0 < δ := by
    -- Keep the operator perturbation inside both the invertible tube and the weighted budget.
    dsimp [δ]
    refine lt_min hρInv_pos ?_
    exact div_pos hδc_pos (by positivity)
  refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
  intro x0 B0 hx0 hB0
  have hRef :
      operatorToMatrix (fderiv ℝ (gradient f) h.xStar) = Gstar := by
    -- Rewrite the frozen derivative to the matrix owner used by the weighted defect norm.
    simpa [Gstar, dfpReferenceHessian, hessianAt] using
      congrArg operatorToMatrix (toEuclideanCLM_quasiNewtonHessianMatrix f h.xStar).symm
  have hxball : x0 ∈ Metric.ball h.xStar ρ := by
    have hxρ : ‖x0 - h.xStar‖ < ρ := by
      exact lt_of_lt_of_le hx0 (by
        dsimp [ε]
        exact min_le_left _ _)
    simpa [Metric.mem_ball, dist_eq_norm] using hxρ
  have hε_le_ratio : ε ≤ δc / (10 * Γ0 + 1) := by
    dsimp [ε]
    exact min_le_right _ _
  have hPointBudget : 10 * Γ0 * ‖x0 - h.xStar‖ ≤ δc := by
    have htmp : ε * (10 * Γ0 + 1) ≤ δc := by
      exact (le_div_iff₀ hden_pos).mp hε_le_ratio
    have hxle : ‖x0 - h.xStar‖ ≤ ε := le_of_lt hx0
    nlinarith
  have hB0_inv : B0.IsInvertible := by
    have hB0_inv_radius : ‖B0 - fderiv ℝ (gradient f) h.xStar‖ < ρInv := by
      exact lt_of_lt_of_le hB0 (by
        dsimp [δ]
        exact min_le_left _ _)
    exact hInvNear hB0_inv_radius
  have hMatNorm :
      ‖operatorToMatrix B0 - Gstar‖ < δ := by
    -- Rewrite the operator perturbation to the canonical matrix spelling once.
    simpa [Gstar] using
      (show ‖operatorToMatrix B0 - dfpReferenceHessian h‖ < δ by
        rw [operatorToMatrix_dfpReferenceError_norm_eq (h := h) (B := B0)]
        exact hB0)
  have hWeightedRaw :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B0 - Gstar) ≤ weightCoeff * δ := by
    -- The fixed inverse-square-root coefficient controls the weighted defect by the ambient
    -- operator perturbation.
    calc
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B0 - Gstar)
          ≤ weightCoeff * ‖operatorToMatrix B0 - Gstar‖ := by
              simpa [Gstar, weightCoeff] using
                (dfpSqrtWeightedMatrixNorm_le_mul_norm
                  (G := Gstar)
                  (E := operatorToMatrix B0 - Gstar))
      _ ≤ weightCoeff * δ := by
            gcongr
  have hδ_le_ratio : δ ≤ δc / (weightCoeff + 1) := by
    dsimp [δ]
    exact min_le_right _ _
  have hWeighted :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B0 - Gstar) ≤ δc := by
    -- Spend the explicit `weightCoeff + 1` cutoff so the weighted defect costs at most one
    -- `δc`.
    have hscale : weightCoeff * δ ≤ δc := by
      have hweight_nonneg : 0 ≤ weightCoeff := by positivity
      have hδ_nonneg : 0 ≤ δ := le_of_lt hδ_pos
      have hweight_le : weightCoeff ≤ weightCoeff + 1 := by linarith
      calc
        weightCoeff * δ ≤ (weightCoeff + 1) * δ := by
          gcongr
        _ ≤ δc := by
          have hmul :
              δ * (weightCoeff + 1) ≤ δc := by
            exact (le_div_iff₀ (by positivity)).mp hδ_le_ratio
          simpa [mul_comm] using hmul
    exact hWeightedRaw.trans hscale
  have hCoupled :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B0 - Gstar) +
          10 * Γ0 * ‖x0 - h.xStar‖ ≤
        2 * δc := by
    -- Spend one `δc` on the weighted Jacobian defect and one `δc` on the point contribution.
    nlinarith [hWeighted, hPointBudget]
  refine ⟨?_, hB0_inv⟩
  -- Assemble the weighted coupled-domain seed after rewriting the frozen derivative back to the
  -- matrix owner used by the defect bound.
  refine ⟨hxball, ?_⟩
  simpa [Gstar, hRef] using hCoupled

/-- Helper for Theorem 5 4 15: once a raw active stopping-aware stage already has a positive-
definite current matrix and the quantitative inverse/contraction budgets, the next iterate stays
in the same curvature ball, contracts by one half, and the transported next matrix stays
positive definite. -/
private theorem dfpStoppingActiveStepControl_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ ξ δ : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    {x : Point} {B Bnext : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hBclose : ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤ 2 * δ)
    (hBpos : (operatorToMatrix B).PosDef)
    (hξ_pos : 0 < ξ)
    (hinv : ‖B.inverse‖ ≤ ξ)
    (hGammaCurrent : h.γ * ‖x - h.xStar‖ ≤ δ / 3)
    (hδ_le : δ ≤ 3 / (26 * ξ))
    (hgrad : gradient f x ≠ 0)
    (hBnext : Bnext ∈ dfpStoppingUpdateFunction f x B) :
    quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ ∧
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ ∧
      (operatorToMatrix Bnext).PosDef := by
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    dfpGradientLocalConvergenceAssumptions h
  have hxLocal : x ∈ Metric.ball h.xStar h.ε := Metric.ball_subset_ball hρle hx
  have hBinv : B.IsInvertible := by
    -- Positive definiteness gives the operator inverse needed by the one-step contraction bound.
    simpa using matrixToOperator_isInvertible_of_posDef (H := operatorToMatrix B) hBpos
  have hContractRaw :
      ξ * (h.γ * ‖x - h.xStar‖ + 2 * δ) ≤ 1 / 2 := by
    -- Spend the explicit `δ ≤ 3 / (26 ξ)` budget together with the current point budget.
    exact dfpStoppingContractBudget h hξ_pos hGammaCurrent hδ_le
  have hContract :
      ξ * (max hLocal.gamma 0 * ‖x - hLocal.xStar‖ + 2 * δ) ≤ 1 / 2 := by
    -- The localized Jacobian owner carries the same `x*` and `γ`, with `γ ≥ 0`.
    rw [show hLocal.gamma = h.γ by rfl, show hLocal.xStar = h.xStar by rfl]
    simpa [max_eq_left h.gamma_nonneg] using hContractRaw
  have hhalf :
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ := by
    -- Apply the local one-step estimate at the current error scale.
    simpa [show hLocal.xStar = h.xStar by rfl] using
      (halfCurrentNextError_of_uniformBounds
        (hF := hLocal)
        (x := x)
        (B := B)
        (ξ := ξ)
        (ε := ‖x - h.xStar‖)
        (δ := δ)
        hxLocal
        hBinv
        hinv
        hBclose
        le_rfl
        hContract)
  have hxnorm : ‖x - h.xStar‖ < ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hx
  have hxnext_lt : ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ < ρ := by
    have hscaled :
        (1 / 2 : ℝ) * ‖x - h.xStar‖ < ρ := by
      have hhalfρ :
          (1 / 2 : ℝ) * ‖x - h.xStar‖ < (1 / 2 : ℝ) * ρ := by
        exact mul_lt_mul_of_pos_left hxnorm (by norm_num)
      have hhalfρ_lt_ρ : (1 / 2 : ℝ) * ρ < ρ := by
        nlinarith
      exact lt_trans hhalfρ hhalfρ_lt_ρ
    exact lt_of_le_of_lt hhalf hscaled
  have hxnext :
      quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ := by
    simpa [Metric.mem_ball, dist_eq_norm] using hxnext_lt
  have hBnextPos :
      (operatorToMatrix Bnext).PosDef := by
    -- Once the active stage stays on the common curvature ball, the DFP update preserves
    -- positive definiteness on the transported Hessian side.
    exact dfpStoppingActivePosDef_of_posDef h hcurvBall hx hxnext hBpos hgrad hBnext
  exact ⟨hxnext, hhalf, hBnextPos⟩

/-- Helper for Theorem 5 4 15: the stopping-aware local radius `quasiNewtonSigma` is controlled
by the current point error once the next iterate already satisfies the half-rate estimate. -/
private theorem dfpStoppingSigma_le_currentError_local
    {f : Point → ℝ}
    {x : Point} {B : Operator} {xStar : Point}
    (hhalf :
      ‖quasiNewtonNextIterate (gradient f) x B - xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - xStar‖) :
    quasiNewtonSigma (gradient f) xStar x B ≤ ‖x - xStar‖ := by
  have hhalf' :
      ‖quasiNewtonNextIterate (gradient f) x B - xStar‖ ≤ ‖x - xStar‖ := by
    have hnorm_nonneg : 0 ≤ ‖x - xStar‖ := norm_nonneg _
    nlinarith
  -- The local radius is the maximum of the current and next point errors.
  dsimp [quasiNewtonSigma]
  exact max_le le_rfl hhalf'

/-- Helper for Theorem 5 4 15: the weighted coupled budget already bounds the current weighted
matrix defect by the raw tube radius `2 * δc`. -/
private theorem dfpStoppingCurrentWeightedError_le_two_mul_delta_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 δc : ℝ}
    {x : Point} {B : Operator}
    (hΓ0 : 0 ≤ Γ0)
    (hbudget :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix B - dfpReferenceHessian h) +
        10 * Γ0 * ‖x - h.xStar‖ ≤
      2 * δc) :
    dfpSqrtWeightedMatrixNorm
        (dfpReferenceHessian h)
        (operatorToMatrix B - dfpReferenceHessian h) ≤
      2 * δc := by
  -- Drop the nonnegative point contribution from the coupled budget to isolate the current
  -- weighted matrix defect.
  nlinarith [hbudget, hΓ0, norm_nonneg (x - h.xStar)]

/-- Helper for Theorem 5 4 15: the weighted coupled budget transports to the ambient operator
tube at the current stage after paying the fixed square-root coefficient once. -/
private theorem dfpStoppingCurrentOperatorTube_of_weightedBudget_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 δc : ℝ}
    {x : Point} {B : Operator}
    (hΓ0 : 0 ≤ Γ0)
    (hbudget :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix B - dfpReferenceHessian h) +
        10 * Γ0 * ‖x - h.xStar‖ ≤
      2 * δc) :
    ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc) := by
  have hRefPos : (dfpReferenceHessian h).PosDef := by
    -- The frozen Hessian at `x*` is positive definite, so the weighted-to-ambient comparison
    -- applies to the current defect matrix.
    simpa [dfpReferenceHessian] using h.xStar_hessian_posDef
  have hCurrentWeighted :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix B - dfpReferenceHessian h) ≤
        2 * δc :=
    dfpStoppingCurrentWeightedError_le_two_mul_delta_local h hΓ0 hbudget
  -- Transport the current weighted defect to the ambient operator norm once so later support
  -- lemmas can work on the cheaper operator surface.
  rw [← operatorToMatrix_dfpReferenceError_norm_eq (h := h) (B := B)]
  exact
    (norm_le_mul_dfpSqrtWeightedMatrixNorm hRefPos).trans <|
      mul_le_mul_of_nonneg_left hCurrentWeighted (by positivity)

/-- Helper for Theorem 5 4 15: once the witness layer fixes a stage radius dominating the
weighted-to-ambient transport coefficient and dominating `h.γ`, a reachable positive-definite
coupled state already exposes the tube, inverse, and point-side inputs needed by the active-step
control lemma. -/
private theorem dfpStoppingReachableControlInputs_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc stageCoeff δStage ρInv ξ : ℝ}
    (hΓ0_nonneg : 0 ≤ Γ0)
    (hGammaDom : h.γ ≤ Γ0)
    (hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff)
    (hStageCoeff_one : 1 ≤ stageCoeff)
    (hδc_nonneg : 0 ≤ δc)
    (hδStage : δStage = stageCoeff * δc)
    (hInvRadius : 2 * δStage < ρInv)
    (hInvBound :
      ∀ ⦃B : Operator⦄,
        ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρInv →
        ‖B.inverse‖ ≤ ξ)
    {x : Point} {B : Operator}
    (hdom :
      (x, B) ∈
        dfpStoppingPosDefCoupledDom_local
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc) :
    ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤ 2 * δStage ∧
      h.γ * ‖x - h.xStar‖ ≤ δStage / 3 ∧
      ‖B.inverse‖ ≤ ξ := by
  rcases hdom with ⟨_hx, hbudget⟩
  have hCurrentTube :
      ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤
        ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc) :=
    dfpStoppingCurrentOperatorTube_of_weightedBudget_local h hΓ0_nonneg hbudget
  have hTube :
      ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤ 2 * δStage := by
    -- Spend the witness-layer stage coefficient only once when upgrading the current tube.
    calc
      ‖B - fderiv ℝ (gradient f) h.xStar‖
          ≤ ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc) := hCurrentTube
      _ ≤ stageCoeff * (2 * δc) := by
            gcongr
      _ = 2 * δStage := by
            rw [hδStage]
            ring
  have hPointBudget :
      Γ0 * ‖x - h.xStar‖ ≤ δc / 5 := by
    -- Drop the nonnegative weighted-defect contribution before spending the point budget.
    have hCurrentWeightedPair :
        0 ≤
          dfpSqrtWeightedMatrixNorm
            (operatorToMatrix (fderiv ℝ (gradient f) h.xStar))
            (operatorToMatrix (x, B).2 - operatorToMatrix (fderiv ℝ (gradient f) h.xStar)) := by
      exact norm_nonneg _
    have hPointTerm :
        10 * Γ0 * ‖x - h.xStar‖ ≤ 2 * δc := by
      nlinarith [hbudget, hCurrentWeightedPair]
    nlinarith
  have hPoint :
      h.γ * ‖x - h.xStar‖ ≤ δStage / 3 := by
    -- First dominate the source coefficient by `Γ0`, then use `stageCoeff ≥ 1` to move from
    -- `δc` to the witness-layer stage radius.
    have hδc_le_stage : δc ≤ δStage := by
      rw [hδStage]
      nlinarith
    calc
      h.γ * ‖x - h.xStar‖ ≤ Γ0 * ‖x - h.xStar‖ := by
            gcongr
      _ ≤ δc / 5 := hPointBudget
      _ ≤ δStage / 3 := by
            nlinarith [hδc_le_stage]
  have hInv :
      ‖B.inverse‖ ≤ ξ := by
    -- The upgraded current tube lies inside the witness-layer inverse-radius neighborhood.
    exact hInvBound (lt_of_le_of_lt hTube hInvRadius)
  exact ⟨hTube, hPoint, hInv⟩

/-- Helper for Theorem 5 4 15: once the active stage is supplied with the explicit inverse/tube
and cutoff control package, the remaining point-side outputs are exactly the next-ball,
half-rate, next-positivity, and one-third secant data needed by the weighted closing step. -/
private theorem dfpStoppingExplicitStageData_of_posDef_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {ρ ξ δ : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    {x : Point} {B Bnext : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hBclose : ‖B - fderiv ℝ (gradient f) h.xStar‖ ≤ 2 * δ)
    (hBpos : (operatorToMatrix B).PosDef)
    (hξ_pos : 0 < ξ)
    (hinv : ‖B.inverse‖ ≤ ξ)
    (hGammaCurrent : h.γ * ‖x - h.xStar‖ ≤ δ / 3)
    (hδ_le : δ ≤ 3 / (26 * ξ))
    (hgrad : gradient f x ≠ 0)
    (hBnext :
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))) :
    quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ ∧
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ ∧
      (operatorToMatrix Bnext).PosDef ∧
      let Gstar : MatrixN := dfpReferenceHessian h
      let S : MatrixN := CFC.sqrt Gstar
      let sTilde : Point := Matrix.toEuclideanLin S (quasiNewtonNextIterate (gradient f) x B - x)
      let yTilde : Point :=
        Matrix.toEuclideanLin S⁻¹ (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
      let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
  have hUpdate :
      Bnext ∈ dfpStoppingUpdateFunction f x B := by
    -- The active branch update set is the singleton containing the explicit DFP update.
    exact
      (mem_dfpStoppingUpdateFunction_of_gradient_ne_zero
        (f := f)
        (x := x)
        (B := B)
        (Bnext := Bnext)
        hgrad).2 hBnext
  rcases
      dfpStoppingActiveStepControl_local
        (h := h)
        (hρ_pos := hρ_pos)
        (hρle := hρle)
        (hcurvBall := hcurvBall)
        (hx := hx)
        (hBclose := hBclose)
        (hBpos := hBpos)
        (hξ_pos := hξ_pos)
        (hinv := hinv)
        (hGammaCurrent := hGammaCurrent)
        (hδ_le := hδ_le)
        (hgrad := hgrad)
        hUpdate with
    ⟨hxnext, hhalf, hBnextPos⟩
  have hSigma :
      let Gstar : MatrixN := dfpReferenceHessian h
      let S : MatrixN := CFC.sqrt Gstar
      let sTilde : Point := Matrix.toEuclideanLin S (quasiNewtonNextIterate (gradient f) x B - x)
      let yTilde : Point :=
        Matrix.toEuclideanLin S⁻¹ (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
      let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3) := by
    -- Once the next point is back in the common ball, the exact one-third secant package is
    -- available with the current active stage frozen.
    exact
      dfpStoppingExactSigmaSecantBound_local
        (h := h)
        (hρle := hρle)
        (hOneThirdBall := hOneThirdBall)
        hx
        hxnext
  exact ⟨hxnext, hhalf, hBnextPos, hSigma⟩

/-- Helper for Theorem 5 4 15: transporting a vector by `S` and then by `S⁻¹` cancels once the
fixed weight `S` is invertible. -/
private theorem weightedTransport_cancel_right_local
    (S : MatrixN)
    (hSdet : IsUnit S.det)
    (s : Point) :
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s) = s := by
  -- Apply `WithLp.ofLp` once so the cancellation becomes the matrix identity `S⁻¹ * S = 1`.
  apply WithLp.ofLp_injective
  have hmul :
      (S⁻¹ * S).mulVec s.ofLp = (1 : MatrixN).mulVec s.ofLp := by
    simpa using
      congrArg (fun A : MatrixN ↦ A.mulVec s.ofLp)
        (Matrix.nonsing_inv_mul S hSdet)
  simpa [Matrix.ofLp_toLpLin (2 : ENNReal) (2 : ENNReal), Matrix.mulVec_mulVec] using hmul

/-- Helper for Theorem 5 4 15: a conjugated matrix action on a weighted step collapses to one
outer inverse-weight transport. -/
private theorem conjugatedWeightedAction_local
    (S B : MatrixN)
    (hSdet : IsUnit S.det)
    (s : Point) :
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s) =
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
  have hCancel :
      Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s) = s :=
    weightedTransport_cancel_right_local S hSdet s
  -- Expand the conjugated action once and then collapse the middle `S⁻¹ ∘ S` transport.
  calc
    Matrix.toEuclideanLin (S⁻¹ * B * S⁻¹) (Matrix.toEuclideanLin S s)
        =
      Matrix.toEuclideanLin S⁻¹
        (Matrix.toEuclideanLin B (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S s))) := by
          rw [QuasiNewton.toEuclideanLin_mul_apply, QuasiNewton.toEuclideanLin_mul_apply]
    _ = Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin B s) := by
          rw [hCancel]

/-- Helper for Theorem 5 4 15: a symmetric invertible weight preserves the Euclidean dot product
when one vector is transported by `S` and the other by `S⁻¹`. -/
private theorem dotProduct_toEuclideanLin_transpose_local
    (A : MatrixN)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin A u) v =
      dotProduct u (Matrix.toEuclideanLin A.transpose v) := by
  -- Expand both pairings to the same finite sum over matrix entries.
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Finset.mul_sum,
    mul_assoc, mul_left_comm, mul_comm]
  rw [Finset.sum_comm]

/-- Helper for Theorem 5 4 15: a symmetric invertible weight preserves the Euclidean dot product
when one vector is transported by `S` and the other by `S⁻¹`. -/
private theorem dotProduct_weightedTransport_eq_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      dotProduct s y := by
  have hCancel :
      Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y) = y := by
    -- Cancel the fixed `S ∘ S⁻¹` transport on the second input before comparing the pairings.
    apply WithLp.ofLp_injective
    have hmul :
        (S * S⁻¹).mulVec y.ofLp = (1 : MatrixN).mulVec y.ofLp := by
      simpa using
        congrArg (fun A : MatrixN ↦ A.mulVec y.ofLp)
          (Matrix.mul_nonsing_inv_cancel_right S (1 : MatrixN) hSdet)
    simpa [Matrix.ofLp_toLpLin (2 : ENNReal) (2 : ENNReal), Matrix.mulVec_mulVec] using hmul
  calc
    dotProduct (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)
        = dotProduct s (Matrix.toEuclideanLin S.transpose (Matrix.toEuclideanLin S⁻¹ y)) := by
            rw [dotProduct_toEuclideanLin_transpose_local]
    _ = dotProduct s (Matrix.toEuclideanLin S (Matrix.toEuclideanLin S⁻¹ y)) := by
          rw [hSsymm.eq]
    _ = dotProduct s y := by
          rw [hCancel]

/-- Helper for Theorem 5 4 15: applying a rank-one matrix `u vᵀ` to a vector is exactly the
scalar action `(vᵀ w) u`. -/
private theorem toEuclideanLin_vecMulVec_apply_local
    (u v w : Point) :
    Matrix.toEuclideanLin (Matrix.vecMulVec u v) w =
      (dotProduct v w) • u := by
  -- Expand the rank-one matrix action once so the dot-product scalar factor is explicit.
  apply WithLp.ofLp_injective
  ext j
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec, dotProduct,
    mul_comm, mul_left_comm, mul_assoc]

/-- Helper for Theorem 5 4 15: symmetry lets `S` move across the Euclidean dot product without
changing the weighted action. -/
private theorem dotProduct_toEuclideanLin_eq_of_symm_local
    {S : MatrixN}
    (hSsymm : S.IsSymm)
    (u v : Point) :
    dotProduct (Matrix.toEuclideanLin S u) v =
      dotProduct u (Matrix.toEuclideanLin S v) := by
  -- Rewrite through the transpose-side action and then collapse the symmetric transpose.
  rw [dotProduct_toEuclideanLin_transpose_local]
  simpa [hSsymm.eq]

/-- Helper for Theorem 5 4 15: conjugating the rank-one projector `s yᵀ` by the fixed symmetric
weight `S` yields the weighted projector built from `S s` and `S⁻¹ y`. -/
private theorem vecMulVec_weightedStep_weightedSecant_conj_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s y : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y) =
      S * Matrix.vecMulVec s y * S⁻¹ := by
  have hSinvSymm : (S⁻¹).IsSymm := by
    -- Symmetry is preserved by inversion of the fixed weight.
    have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
      simpa [hSsymm.eq] using Matrix.transpose_nonsing_inv S
    exact hSinvTrans
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both conjugated rank-one actions on an arbitrary test vector.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S⁻¹ y)) z
          = (dotProduct (Matrix.toEuclideanLin S⁻¹ y) z) • Matrix.toEuclideanLin S s := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
      _ = (dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm_local hSinvSymm]
      _ = Matrix.toEuclideanLin S
            ((dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • s) := by
              rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s y * S⁻¹) z := by
            have hApply :
                Matrix.toEuclideanLin (Matrix.vecMulVec s y) (Matrix.toEuclideanLin S⁻¹ z) =
                  (dotProduct y (Matrix.toEuclideanLin S⁻¹ z)) • s := by
              simpa using
                toEuclideanLin_vecMulVec_apply_local s y (Matrix.toEuclideanLin S⁻¹ z)
            rw [← hApply, QuasiNewton.toEuclideanLin_mul_apply, QuasiNewton.toEuclideanLin_mul_apply]

/-- Helper for Theorem 5 4 15: conjugating the self-outer-product `s sᵀ` by the fixed symmetric
weight `S` yields the weighted self-outer-product of `S s`. -/
private theorem vecMulVec_weightedStep_self_conj_local
    {S : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (s : Point) :
    Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s) =
      S * Matrix.vecMulVec s s * S := by
  apply Matrix.toEuclideanLin.injective
  ext z i
  exact congrArg (fun v : Point ↦ v i) <| by
    -- Compare both weighted self-outer-product actions on the same test vector.
    calc
      Matrix.toEuclideanLin
          (Matrix.vecMulVec (Matrix.toEuclideanLin S s) (Matrix.toEuclideanLin S s)) z
          = (dotProduct (Matrix.toEuclideanLin S s) z) • Matrix.toEuclideanLin S s := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.vecMulVec_mulVec]
      _ = (dotProduct s (Matrix.toEuclideanLin S z)) • Matrix.toEuclideanLin S s := by
            rw [dotProduct_toEuclideanLin_eq_of_symm_local hSsymm]
      _ = Matrix.toEuclideanLin S ((dotProduct s (Matrix.toEuclideanLin S z)) • s) := by
            rw [LinearMap.map_smul]
      _ = Matrix.toEuclideanLin (S * Matrix.vecMulVec s s * S) z := by
            have hApply :
                Matrix.toEuclideanLin (Matrix.vecMulVec s s) (Matrix.toEuclideanLin S z) =
                  (dotProduct s (Matrix.toEuclideanLin S z)) • s := by
              simpa using
                toEuclideanLin_vecMulVec_apply_local s s (Matrix.toEuclideanLin S z)
            rw [← hApply, QuasiNewton.toEuclideanLin_mul_apply, QuasiNewton.toEuclideanLin_mul_apply]

/-- Helper for Theorem 5 4 15: conjugating a positive-definite matrix by an invertible symmetric
weight preserves positive definiteness. -/
private theorem conjugatedPosDef_local
    {S B : MatrixN}
    (hSdet : IsUnit S.det)
    (hSsymm : S.IsSymm)
    (hBpos : B.PosDef) :
    (S⁻¹ * B * S⁻¹).PosDef := by
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det S hSdet
  have hSinvUnit : IsUnit (S⁻¹) := (Matrix.isUnit_iff_isUnit_det (S⁻¹)).2 hSinvDet
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    simpa [hSsymm.eq] using Matrix.transpose_nonsing_inv S
  -- Collapse the star on `S⁻¹` using symmetry and invoke the standard conjugation theorem.
  simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial, hSinvTrans,
    Matrix.mul_assoc] using
    ((Matrix.IsUnit.posDef_star_right_conjugate_iff (U := S⁻¹) (x := B) hSinvUnit).2 hBpos)

/-- Helper for Theorem 5 4 15: on the explicit active stopping-aware PosDef stage, the
normalized weighted data already provide the symmetry, nonzero-step, and positive denominator
facts needed by the projector-side closing lemmas. -/
private theorem dfpStoppingExplicitStageDenominators_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {x : Point} {B : Operator}
    (hBpos : (operatorToMatrix B).PosDef)
    (hgrad : gradient f x ≠ 0)
    (hSigmaPkg :
      let Gstar : MatrixN := dfpReferenceHessian h
      let S : MatrixN := CFC.sqrt Gstar
      let sTilde : Point := Matrix.toEuclideanLin S (quasiNewtonNextIterate (gradient f) x B - x)
      let yTilde : Point :=
        Matrix.toEuclideanLin S⁻¹
          (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
      let βk : ℝ :=
        ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
      ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖ ∧ βk ∈ Set.Icc (0 : ℝ) (1 / 3)) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
    let s : Point := quasiNewtonNextIterate (gradient f) x B - x
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point :=
      Matrix.toEuclideanLin S⁻¹
        (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
    let βk : ℝ :=
      ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
    Btilde.PosDef ∧
      Btilde.IsSymm ∧
      sTilde ≠ 0 ∧
      0 < dotProduct sTilde yTilde ∧
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
  dsimp at hSigmaPkg
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
  set s : Point := quasiNewtonNextIterate (gradient f) x B - x
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point :=
    Matrix.toEuclideanLin S⁻¹
      (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
  let βk : ℝ :=
    ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
  rcases hSigmaPkg with ⟨hResTilde, hBetaIcc⟩
  have hBsymm : (operatorToMatrix B).IsSymm := by
    -- Positive definiteness of the current matrix gives the symmetric spelling needed by the
    -- weighted projector identities.
    simpa [Matrix.isHermitian_iff_isSymm] using hBpos.isHermitian
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` stays positive definite on the whole theorem-local route.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the frozen square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    -- Symmetry is preserved by inversion of the fixed weight.
    simpa [hStrans] using Matrix.transpose_nonsing_inv S
  have hBtildePos : Btilde.PosDef := by
    -- The weighted conjugation keeps the current positive-definite Hessian approximation positive
    -- definite on the frozen stage.
    simpa [Btilde] using
      conjugatedPosDef_local
        (hSdet := hSdet)
        (hSsymm := hSsymm)
        (hBpos := hBpos)
  have hBtildeSymm : Btilde.IsSymm := by
    -- Conjugating the symmetric current matrix by the symmetric inverse weight keeps it
    -- symmetric.
    simpa [Btilde, Matrix.IsSymm, Matrix.transpose_mul, hSinvTrans, hBsymm.eq,
      Matrix.mul_assoc]
  have hBinv : B.IsInvertible := by
    -- The active-step nonstationarity only needs invertibility of the current Jacobian model.
    simpa using matrixToOperator_isInvertible_of_posDef (H := operatorToMatrix B) hBpos
  have hsNe : s ≠ 0 := by
    -- A zero weighted step would force the active quasi-Newton step itself to be stationary.
    intro hsZero
    exact
      quasiNewtonNextIterate_ne_of_gradient_ne_zero (f := gradient f) hBinv hgrad
        (sub_eq_zero.mp hsZero)
  have hsTildeRecover :
      Matrix.toEuclideanLin S⁻¹ sTilde = s := by
    -- Cancel the fixed `S⁻¹ ∘ S` transport before passing nonzeroness to the weighted step.
    simpa [sTilde] using weightedTransport_cancel_right_local S hSdet s
  have hsTildeNe : sTilde ≠ 0 := by
    -- The weighted step vanishes only when the original active step vanishes.
    intro hsTildeZero
    exact hsNe <| by simpa [hsTildeZero] using hsTildeRecover.symm
  have hBetaLtOne : βk < 1 := by
    -- The exact one-third package keeps the residual coefficient inside the guarded range.
    nlinarith [hBetaIcc.2]
  have hSecantPos :
      0 < dotProduct sTilde yTilde := by
    -- Treat the active weighted secant data as the `M = 1` instance of the local curvature
    -- lemma.
    simpa [sTilde, yTilde] using
      curvaturePairing_pos_of_inverseSecantResidual_le
        (1 : MatrixN)
        (by simp)
        (by simp)
        βk
        hBetaLtOne
        sTilde
        yTilde
        (by simpa using hResTilde)
        (by simpa using hsTildeNe)
  have hWeightedAction :
      Matrix.toEuclideanLin Btilde sTilde =
        Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
    -- Transport the current Hessian action through the weighted conjugation once so the
    -- quadratic denominator can be compared on the original stage.
    simpa [Btilde, sTilde] using
      conjugatedWeightedAction_local S (operatorToMatrix B) hSdet s
  have hWeightedQuadratic :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) =
        dotProduct s (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
    -- The same fixed-weight transport preserves the quadratic denominator exactly.
    calc
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)
          = dotProduct (Matrix.toEuclideanLin S s)
              (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s)) := by
                rw [hWeightedAction]
      _ = dotProduct s (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
            simpa [sTilde] using
              dotProduct_weightedTransport_eq_local
                hSdet
                hSsymm
                s
                (Matrix.toEuclideanLin (operatorToMatrix B) s)
  have hQuadraticPos :
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
    -- Move the weighted quadratic denominator back to the original positive-definite quadratic
    -- form once.
    calc
      0 < dotProduct s (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
            have hsNeLp : s.ofLp ≠ 0 := by
              simpa using hsNe
            have hBs :
                (operatorToMatrix B).mulVec s.ofLp = (B s).ofLp := by
              simpa using (Matrix.ofLp_toEuclideanLin_apply (operatorToMatrix B) s).symm
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, hBs] using
              hBpos.dotProduct_mulVec_pos hsNeLp
      _ = dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
            rw [← hWeightedQuadratic]
  exact ⟨hBtildePos, hBtildeSymm, hsTildeNe, hSecantPos, hQuadraticPos⟩

/-- Helper for Theorem 5 4 15: on the frozen weighted stage, the current weighted defect is
exactly the operator norm of the normalized defect matrix `Btilde - 1`. -/
private theorem dfpStoppingExplicitStageCurrentDefectNorm_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {B : Operator} :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
    dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B - Gstar) = ‖Btilde - 1‖ := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` is positive definite, so the fixed square root is invertible.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root stays invertible on the same surface.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hSq : S * S = Gstar := by
    -- Squaring the chosen square root recovers the frozen Hessian.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating `Gstar = S * S` by `S⁻¹` collapses to the identity matrix.
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv S hSdet]
  calc
    dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B - Gstar)
        = ‖S⁻¹ * (operatorToMatrix B - Gstar) * S⁻¹‖ := by
            simp [dfpSqrtWeightedMatrixNorm, Gstar, S, Matrix.mul_assoc]
    _ = ‖S⁻¹ * operatorToMatrix B * S⁻¹ - 1‖ := by
          congr 1
          have hMat :
              S⁻¹ * (operatorToMatrix B - Gstar) * S⁻¹ =
                S⁻¹ * operatorToMatrix B * S⁻¹ - S⁻¹ * Gstar * S⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
          simpa [hConjGstar] using hMat
    _ = ‖Btilde - 1‖ := by
          simp [Btilde, Matrix.mul_assoc]

/-- Helper for Theorem 5 4 15: conjugating the explicit active DFP update by the fixed
square-root weight gives the corresponding frozen weighted BFGS stage. -/
private theorem dfpStoppingExplicitStageUpdate_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {x : Point} {B Bnext : Operator}
    (hBpos : (operatorToMatrix B).PosDef)
    (hBnext :
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
    let s : Point := quasiNewtonNextIterate (gradient f) x B - x
    let y : Point := gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point := Matrix.toEuclideanLin S⁻¹ y
    S⁻¹ * operatorToMatrix Bnext * S⁻¹ = bfgsHessianUpdate Btilde sTilde yTilde := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
  set s : Point := quasiNewtonNextIterate (gradient f) x B - x
  set y : Point := gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point := Matrix.toEuclideanLin S⁻¹ y
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` stays positive definite throughout the stage normalization.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hStrans : S.transpose = S := by
    -- Over `ℝ`, the fixed square root is symmetric.
    simpa [S, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using
      (CFC.sqrt_nonneg Gstar).star_eq
  have hSsymm : S.IsSymm := hStrans
  have hSinvTrans : (S⁻¹).transpose = S⁻¹ := by
    -- Symmetry is preserved by inversion of the fixed weight.
    simpa [hStrans] using Matrix.transpose_nonsing_inv S
  have hSinvSymm : (S⁻¹).IsSymm := hSinvTrans
  have hSinvDet : IsUnit (S⁻¹).det := Matrix.isUnit_nonsing_inv_det S hSdet
  have hBsymm : (operatorToMatrix B).IsSymm := by
    -- Positive definiteness provides the symmetric spelling used by the explicit-base formula.
    simpa [Matrix.isHermitian_iff_isSymm] using hBpos.isHermitian
  have hBtildeSymm : Btilde.IsSymm := by
    -- Conjugating by the symmetric inverse square root preserves symmetry.
    change (S⁻¹ * operatorToMatrix B * S⁻¹).transpose = S⁻¹ * operatorToMatrix B * S⁻¹
    simp [Matrix.transpose_mul, Matrix.mul_assoc, hSinvTrans, hBsymm.eq]
  have hWeightedDen :
      dotProduct sTilde yTilde = dotProduct s y := by
    -- The fixed weighted transport preserves the secant denominator exactly.
    simpa [sTilde, yTilde] using
      dotProduct_weightedTransport_eq_local hSdet hSsymm s y
  have hWeightedAction :
      Matrix.toEuclideanLin Btilde sTilde =
        Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
    -- Transport the current Hessian action through the weighted conjugation once.
    simpa [Btilde, sTilde] using
      conjugatedWeightedAction_local S (operatorToMatrix B) hSdet s
  have hWeightedQuadratic :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) =
        dotProduct s (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
    -- The same transport preserves the quadratic denominator from the explicit update formula.
    calc
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)
          = dotProduct (Matrix.toEuclideanLin S s)
              (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s)) := by
                rw [hWeightedAction]
      _ = dotProduct s (Matrix.toEuclideanLin (operatorToMatrix B) s) := by
            simpa [sTilde] using
              dotProduct_weightedTransport_eq_local
                hSdet
                hSsymm
                s
                (Matrix.toEuclideanLin (operatorToMatrix B) s)
  have hWeightedQuadraticMulVec :
      sTilde.ofLp ⬝ᵥ Btilde.mulVec sTilde.ofLp =
        s.ofLp ⬝ᵥ (operatorToMatrix B).mulVec s.ofLp := by
    -- Rewrite the point-level quadratic denominator into the raw `mulVec` spelling once.
    have hBs :
        (operatorToMatrix B).mulVec s.ofLp = (B s).ofLp := by
      simpa using (Matrix.ofLp_toEuclideanLin_apply (operatorToMatrix B) s).symm
    calc
      sTilde.ofLp ⬝ᵥ Btilde.mulVec sTilde.ofLp
          = s.ofLp ⬝ᵥ (B s).ofLp := by
              simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hWeightedQuadratic
      _ = s.ofLp ⬝ᵥ (operatorToMatrix B).mulVec s.ofLp := by
            rw [hBs]
  have hWeightedSecantOuter :
      Matrix.vecMulVec yTilde yTilde = S⁻¹ * Matrix.vecMulVec y y * S⁻¹ := by
    -- The secant rank-one term conjugates directly into weighted coordinates.
    simpa [yTilde] using
      vecMulVec_weightedStep_self_conj_local hSinvDet hSinvSymm y
  have hWeightedModelOuter :
      Matrix.vecMulVec
          (Matrix.toEuclideanLin Btilde sTilde)
          (Matrix.toEuclideanLin Btilde sTilde) =
        S⁻¹ *
          Matrix.vecMulVec
            (Matrix.toEuclideanLin (operatorToMatrix B) s)
            (Matrix.toEuclideanLin (operatorToMatrix B) s) *
          S⁻¹ := by
    -- The transported `B s` rank-one term has the same weighted conjugation shape.
    calc
      Matrix.vecMulVec
          (Matrix.toEuclideanLin Btilde sTilde)
          (Matrix.toEuclideanLin Btilde sTilde)
          =
        Matrix.vecMulVec
          (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s))
          (Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin (operatorToMatrix B) s)) := by
            rw [hWeightedAction]
      _ =
        S⁻¹ *
          Matrix.vecMulVec
            (Matrix.toEuclideanLin (operatorToMatrix B) s)
            (Matrix.toEuclideanLin (operatorToMatrix B) s) *
          S⁻¹ := by
            simpa using
              vecMulVec_weightedStep_self_conj_local
                hSinvDet
                hSinvSymm
                (Matrix.toEuclideanLin (operatorToMatrix B) s)
  have hWeightedModelOuterMulVec :
      Matrix.vecMulVec (Btilde.mulVec sTilde.ofLp) (Btilde.mulVec sTilde.ofLp) =
        S⁻¹ *
          Matrix.vecMulVec
            ((operatorToMatrix B).mulVec s.ofLp)
            ((operatorToMatrix B).mulVec s.ofLp) *
          S⁻¹ := by
    -- Rewrite the transported `B s` rank-one term to the raw `mulVec` spelling used by the
    -- explicit-base owner.
    have hBs :
        (operatorToMatrix B).mulVec s.ofLp = (B s).ofLp := by
      simpa using (Matrix.ofLp_toEuclideanLin_apply (operatorToMatrix B) s).symm
    calc
      Matrix.vecMulVec (Btilde.mulVec sTilde.ofLp) (Btilde.mulVec sTilde.ofLp)
          =
        S⁻¹ * Matrix.vecMulVec (B s) (B s) * S⁻¹ := by
            simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hWeightedModelOuter
      _ =
        S⁻¹ *
          Matrix.vecMulVec
            ((operatorToMatrix B).mulVec s.ofLp)
            ((operatorToMatrix B).mulVec s.ofLp) *
          S⁻¹ := by
            simpa [hBs]
  -- Rewrite the explicit DFP stage through the canonical Hessian BFGS update, then conjugate
  -- each explicit-base term once into the `Btilde/sTilde/yTilde` spelling.
  rw [hBnext, operatorToMatrix_matrixToOperator, jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate]
  rw [bfgsHessianUpdate_eq_explicitBase (operatorToMatrix B) hBsymm s y]
  rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtildeSymm sTilde yTilde]
  rw [hWeightedDen, hWeightedQuadraticMulVec, hWeightedSecantOuter, hWeightedModelOuterMulVec]
  simp [Btilde, Matrix.mul_assoc, Matrix.mul_add, Matrix.add_mul, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.smul_mul, Matrix.mul_smul]

/-- Helper for Theorem 5 4 15: on the frozen weighted stage, the next weighted defect is exactly
the operator norm of the normalized BFGS defect `bfgsHessianUpdate Btilde sTilde yTilde - 1`. -/
private theorem dfpStoppingExplicitStageNextDefectNorm_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {x : Point} {B Bnext : Operator}
    (hBpos : (operatorToMatrix B).PosDef)
    (hBnext :
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))) :
    let Gstar : MatrixN := dfpReferenceHessian h
    let S : MatrixN := CFC.sqrt Gstar
    let Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
    let s : Point := quasiNewtonNextIterate (gradient f) x B - x
    let sTilde : Point := Matrix.toEuclideanLin S s
    let yTilde : Point :=
      Matrix.toEuclideanLin S⁻¹
        (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
    dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix Bnext - Gstar) =
      ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖ := by
  dsimp
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
  set s : Point := quasiNewtonNextIterate (gradient f) x B - x
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point :=
    Matrix.toEuclideanLin S⁻¹
      (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
  have hGstarPos : Gstar.PosDef := by
    -- The frozen Hessian at `x*` remains positive definite on the normalized stage.
    simpa [Gstar, dfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    -- Its positive square root is invertible as well.
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  let _ := hSdet.invertible
  have hSq : S * S = Gstar := by
    -- Squaring the fixed square root recovers the frozen Hessian.
    simpa [pow_two, S] using CFC.sq_sqrt Gstar hGstarPos.posSemidef.nonneg
  have hConjGstar : S⁻¹ * Gstar * S⁻¹ = (1 : MatrixN) := by
    -- Conjugating `Gstar = S * S` by `S⁻¹` collapses to the identity matrix.
    calc
      S⁻¹ * Gstar * S⁻¹ = S⁻¹ * (S * S) * S⁻¹ := by rw [hSq]
      _ = ((S⁻¹ * S) * S) * S⁻¹ := by simp [Matrix.mul_assoc]
      _ = (((1 : MatrixN) * S) * S⁻¹) := by
            rw [Matrix.nonsing_inv_mul S hSdet]
      _ = S * S⁻¹ := by simp
      _ = 1 := by
            rw [Matrix.mul_nonsing_inv S hSdet]
  have hStageUpdate :
      S⁻¹ * operatorToMatrix Bnext * S⁻¹ = bfgsHessianUpdate Btilde sTilde yTilde := by
    -- Transport the explicit active DFP stage once into the frozen weighted BFGS stage.
    simpa [Gstar, S, Btilde, s, sTilde, yTilde] using
      dfpStoppingExplicitStageUpdate_local
        (h := h)
        (x := x)
        (B := B)
        (Bnext := Bnext)
        hBpos
        hBnext
  calc
    dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix Bnext - Gstar)
        = ‖S⁻¹ * (operatorToMatrix Bnext - Gstar) * S⁻¹‖ := by
            simp [dfpSqrtWeightedMatrixNorm, Gstar, S, Matrix.mul_assoc]
    _ = ‖S⁻¹ * operatorToMatrix Bnext * S⁻¹ - 1‖ := by
          congr 1
          have hMat :
              S⁻¹ * (operatorToMatrix Bnext - Gstar) * S⁻¹ =
                S⁻¹ * operatorToMatrix Bnext * S⁻¹ - S⁻¹ * Gstar * S⁻¹ := by
            rw [Matrix.mul_sub, Matrix.sub_mul]
          simpa [hConjGstar] using hMat
    _ = ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖ := by
          exact congrArg (fun M : MatrixN ↦ ‖M - 1‖) hStageUpdate

/-- Helper for Theorem 5 4 15: the frozen next defect splits into the explicit rank-one core
plus the secant-residual cross bucket already known to be `O(βk)`. -/
private theorem dfpStoppingExplicitStageDefectSplit_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hρ : dotProduct sTilde yTilde ≠ 0)
    (hq : dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0) :
    let E : MatrixN := Btilde - 1
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let δ : Point := yTilde - a
    let ρ : ℝ := dotProduct sTilde yTilde
    let q : ℝ := dotProduct sTilde a
    let Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
    bfgsHessianUpdate Btilde sTilde yTilde - 1 =
      (E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a) +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := by
  dsimp
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set δ : Point := yTilde - a
  set ρ : ℝ := dotProduct sTilde yTilde
  set q : ℝ := dotProduct sTilde a
  set Q : MatrixN := 1 - ρ⁻¹ • Matrix.vecMulVec sTilde yTilde
  have hDefectSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        (1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          (ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) := by
    -- Keep the proved left-projected split in the local frozen-stage spelling before recoupling.
    simpa [E, a, ρ, q, Q] using
      bfgsDefect_eq_leftProjectedCore_plus_residualBundle_local
        Btilde
        hBtilde
        sTilde
        yTilde
        hρ
        hq
  have hCoupledCore :
      ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
          q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) =
        E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) := by
    -- Recouple the unstable block onto the exact projected-model residual before separating the
    -- secant-residual cross bucket.
    subst δ
    simpa [E, a, ρ, q, Q] using
      coupledDefect_normalForm_local Btilde hBtilde sTilde yTilde
  have hCoupledSplit :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        (E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)) +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := by
    -- Move the explicit secant-residual cross bucket outside the recoupled unstable block once.
    calc
      bfgsHessianUpdate Btilde sTilde yTilde - 1
          =
        ((1 - q⁻¹ • Matrix.vecMulVec a sTilde) * (E * Q) +
            q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose (yTilde - sTilde))) +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := by
            rw [hDefectSplit]
            abel_nf
      _ =
        (E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)) +
          ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := by
            rw [hCoupledCore]
  have hExplicitCore :
      E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ) =
        E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a := by
    -- Then rewrite the recoupled block once into the explicit rank-one-difference core.
    simpa [E, a, δ, ρ, q, Q] using
      dfpStoppingCoupledCore_eq_explicitRankOneDifference_local
        Btilde
        sTilde
        yTilde
        hρ
        hq
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1
        =
      (E * Q + q⁻¹ • Matrix.vecMulVec a (Matrix.toEuclideanLin Q.transpose δ)) +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := hCoupledSplit
    _ =
      (E + ρ⁻¹ • Matrix.vecMulVec sTilde yTilde - q⁻¹ • Matrix.vecMulVec a a) +
        ρ⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde := by
          rw [hExplicitCore]

/-- Helper for Theorem 5 4 15: the exact normalized secant tail on the frozen active stage is
already `O(βk)` with the coarse universal constant `5`. -/
private theorem dfpStoppingNormalizedSecantTailBound_local
    {βk : ℝ} {sTilde yTilde : Point}
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hCurv : 0 < dotProduct sTilde yTilde) :
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde‖ ≤
      5 * βk := by
  set ρcurv : ℝ := dotProduct sTilde yTilde
  set Q : MatrixN := 1 - ρcurv⁻¹ • Matrix.vecMulVec sTilde yTilde
  set projectedResidual : Point := Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)
  have hProjectedResidualNorm :
      ‖projectedResidual‖ ≤ (3 : ℝ) * βk * ‖sTilde‖ := by
    -- The projector-side secant residual already has the coarse `3 * βk * ‖s̃‖` bound.
    have hProjectedResidualNorm' :
        ‖Matrix.toEuclideanLin Q.transpose (yTilde - sTilde)‖ ≤ (3 : ℝ) * βk * ‖sTilde‖ := by
      simpa [ρcurv, Q] using
        projectedSecantResidual_norm_le_three_mul_beta_step_local
          hβk
          hres
          hsTilde
          hCurv
    simpa [projectedResidual] using hProjectedResidualNorm'
  have hsNorm_pos : 0 < ‖sTilde‖ := norm_pos_iff.mpr hsTilde
  have hsNormSq_ne : ‖sTilde‖ ^ (2 : ℕ) ≠ 0 := by
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hsTilde)
  have hCross :
      ‖ρcurv⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ ≤ 2 * βk := by
    -- The explicit cross bucket is already `O(βk)` on the same one-third surface.
    simpa [ρcurv] using weightedResidualCrossBucketBound_local hβk hres hsTilde hCurv
  have hProjectedTail :
      ‖(‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual‖ ≤ 3 * βk := by
    have hScaledRankOne :
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual =
          Matrix.vecMulVec (((‖sTilde‖ ^ (2 : ℕ))⁻¹ : ℝ) • sTilde) projectedResidual := by
      ext i j
      simp [Matrix.vecMulVec_apply, mul_assoc]
    -- Convert the normalized rank-one bucket to a scalar quotient of the projected residual norm.
    calc
      ‖(‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual‖
          = ‖Matrix.vecMulVec (((‖sTilde‖ ^ (2 : ℕ))⁻¹ : ℝ) • sTilde) projectedResidual‖ := by
              rw [hScaledRankOne]
      _ ≤ ‖(((‖sTilde‖ ^ (2 : ℕ))⁻¹ : ℝ) • sTilde)‖ * ‖projectedResidual‖ := by
            exact vecMulVec_opNorm_le_mul_local
              (((‖sTilde‖ ^ (2 : ℕ))⁻¹ : ℝ) • sTilde)
              projectedResidual
      _ = ‖projectedResidual‖ / ‖sTilde‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_nonneg (by positivity)]
            field_simp [hsNorm_pos.ne']
      _ ≤ 3 * βk := by
            exact (div_le_iff₀ hsNorm_pos).2 <| by
              simpa [mul_assoc, mul_left_comm, mul_comm] using hProjectedResidualNorm
  have hProjectedResidual :
      projectedResidual =
        ((‖sTilde‖ ^ (2 : ℕ) / dotProduct sTilde yTilde) • yTilde) - sTilde := by
    -- Normalize the projected residual once before separating the exact secant tail.
    exact
      projectedSecantResidual_eq_curvatureScaledSecant_minus_step_local
        sTilde
        yTilde
        hCurv.ne'
  have hTailDecomposition :
      (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde =
        ρcurv⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual := by
    -- Decompose the normalized tail into the explicit cross bucket plus the projected residual.
    rw [hProjectedResidual]
    ext i j
    simp [Matrix.vecMulVec_apply, sub_eq_add_neg, pow_two, ρcurv]
    field_simp [hCurv.ne', hsNormSq_ne]
    ring
  calc
    ‖(dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
        (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde‖
        =
      ‖ρcurv⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde +
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual‖ := by
            rw [hTailDecomposition]
    _ ≤ ‖ρcurv⁻¹ • Matrix.vecMulVec (yTilde - sTilde) yTilde‖ +
          ‖(‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde projectedResidual‖ := by
            exact norm_add_le _ _
    _ ≤ 2 * βk + 3 * βk := by
          gcongr
    _ = 5 * βk := by
          ring

/-- Helper for Theorem 5 4 15: subtracting the exact normalized secant tail rewrites the frozen
active-stage defect to the exact self-secant BFGS defect, so the remaining frontier is purely a
current-matrix estimate. -/
private theorem bfgsTailSubtractedDefect_eq_selfSecantDefect_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde yTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hsTilde : sTilde ≠ 0) :
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    let nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde) =
      bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
  dsimp
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  set nrm2 : ℝ := ‖sTilde‖ ^ (2 : ℕ)
  have hq : q ≠ 0 := hQuadraticPos.ne'
  have hDotSelf : dotProduct sTilde sTilde = nrm2 := by
    -- The self-secant curvature denominator is exactly the Euclidean squared norm.
    simpa [dotProduct, nrm2, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  -- Cancel the exact normalized secant tail immediately so the expression no longer depends on
  -- `yTilde`.
  calc
    bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde)
        =
      (Btilde + (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          q⁻¹ • Matrix.vecMulVec a a) - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde) := by
            rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde yTilde]
            simp [a, q]
    _ = Btilde + nrm2⁻¹ • Matrix.vecMulVec sTilde sTilde - q⁻¹ • Matrix.vecMulVec a a - 1 := by
          abel_nf
    _ = bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
          rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde sTilde]
          simp [a, q, hDotSelf]

/-- Helper for Theorem 5 4 15: every matrix quadratic form is controlled by the ambient
operator norm of the matrix. -/
private theorem matrixQuadratic_abs_le_opNorm_local
    (M : MatrixN)
    (z : Point) :
    |dotProduct z (Matrix.toEuclideanLin M z)| ≤ ‖M‖ * ‖z‖ ^ (2 : ℕ) := by
  have hInner :
      |dotProduct z (Matrix.toEuclideanLin M z)| ≤
        ‖z‖ * ‖Matrix.toEuclideanLin M z‖ := by
    -- First isolate the scalar quadratic form by Cauchy-Schwarz.
    let T : Point →L[ℝ] Point :=
      (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) M
    have hInnerT : |inner ℝ z (T z)| ≤ ‖z‖ * ‖T z‖ := by
      simpa using (norm_inner_le_norm (𝕜 := ℝ) z (T z))
    have hEq : inner ℝ z (T z) = dotProduct z (Matrix.toEuclideanLin M z) := by
      simpa [T] using Matrix.inner_toEuclideanCLM M z z
    rw [hEq] at hInnerT
    simpa [T] using hInnerT
  have hAction :
      ‖Matrix.toEuclideanLin M z‖ ≤ ‖M‖ * ‖z‖ := by
    -- Then bound the matrix action by the ambient operator norm.
    simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using Matrix.l2_opNorm_mulVec M z
  calc
    |dotProduct z (Matrix.toEuclideanLin M z)| ≤ ‖z‖ * ‖Matrix.toEuclideanLin M z‖ := hInner
    _ ≤ ‖z‖ * (‖M‖ * ‖z‖) := by
          gcongr
    _ = ‖M‖ * ‖z‖ ^ (2 : ℕ) := by
          ring

/-- Helper for Theorem 5 4 15: the self-secant BFGS Hessian update is still symmetric and sends
the secant direction `s̃` to itself. -/
private theorem bfgsSelfSecantFixesStep_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hsTilde : sTilde ≠ 0) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    H.IsSymm ∧ Matrix.toEuclideanLin H sTilde = sTilde := by
  dsimp
  have hDotSelf :
      dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    -- The self-secant denominator is exactly the Euclidean squared norm.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hDotSelf_ne : dotProduct sTilde sTilde ≠ 0 := by
    rw [hDotSelf]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hsTilde)
  constructor
  · -- The explicit self-secant BFGS formula is a sum of symmetric rank-one terms.
    rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde sTilde]
    simpa [sub_eq_add_neg, add_assoc, hDotSelf] using
      hBtilde.add
        (((outerSelf_isSymm sTilde).smul ((dotProduct sTilde sTilde)⁻¹)).add
          ((outerSelf_isSymm (Matrix.toEuclideanLin Btilde sTilde)).smul
            (-(dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))⁻¹)))
  · -- The canonical BFGS secant equation becomes `H s̃ = s̃` on the self-secant slice.
    simpa using
      bfgsHessianUpdate_mulVec
        Btilde
        sTilde
        sTilde
        hDotSelf_ne
        hQuadraticPos.ne'

/-- Helper for Theorem 5 4 15: on the orthogonal complement of `s̃`, the self-secant BFGS
quadratic form differs from the current quadratic form by one explicit nonnegative correction. -/
private theorem bfgsSelfSecantOrthogonalBase_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    {z : Point}
    (hz : dotProduct z sTilde = 0) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    dotProduct z (Matrix.toEuclideanLin H z) =
      dotProduct z (Matrix.toEuclideanLin Btilde z) - (dotProduct z a) ^ (2 : ℕ) / q := by
  dsimp
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  have hq : q ≠ 0 := hQuadraticPos.ne'
  -- Expand the self-secant BFGS formula once and use `z ⟂ s̃` to kill the secant term.
  rw [bfgsHessianUpdate_eq_explicitBase Btilde hBtilde sTilde sTilde]
  simp [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, hz, a, q, dotProduct_smul, smul_dotProduct,
    dotProduct_comm, Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec,
    Matrix.sub_mulVec, dotProduct_add, dotProduct_sub]
  field_simp [hq]

/-- Helper for Theorem 5 4 15: on the orthogonal complement of `s̃`, the self-secant BFGS
quadratic form is exactly the current quadratic form of a shifted vector. -/
private theorem bfgsSelfSecantOrthogonalQuadraticForm_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    {z : Point}
    (hz : dotProduct z sTilde = 0) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    let a : Point := Matrix.toEuclideanLin Btilde sTilde
    let q : ℝ := dotProduct sTilde a
    let tau : ℝ := -(dotProduct z a) / q
    dotProduct z (Matrix.toEuclideanLin H z) =
      dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) := by
  dsimp
  set H : MatrixN := bfgsHessianUpdate Btilde sTilde sTilde
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  set q : ℝ := dotProduct sTilde a
  set tau : ℝ := -(dotProduct z a) / q
  have hq : q ≠ 0 := hQuadraticPos.ne'
  have hSymmEval :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde z) = dotProduct z a := by
    -- Symmetry moves the matrix action from the left row factor back to `a = B̃ s̃`.
    calc
      dotProduct sTilde (Matrix.toEuclideanLin Btilde z)
          = Matrix.vecMul sTilde Btilde ⬝ᵥ z := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.dotProduct_mulVec]
      _ = dotProduct a z := by
            have hVecMul : Matrix.vecMul sTilde Btilde = a := by
              simpa [a, hBtilde.eq] using Matrix.vecMul_transpose Btilde sTilde
            simpa [dotProduct, hVecMul]
      _ = dotProduct z a := by
            rw [dotProduct_comm]
  have hBase :=
    bfgsSelfSecantOrthogonalBase_local
      Btilde hBtilde sTilde hQuadraticPos hz
  have hTauImage :
      Matrix.toEuclideanLin Btilde (tau • sTilde) = tau • a := by
    simp [a]
  have hShift :
      dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) =
        dotProduct z (Matrix.toEuclideanLin Btilde z) - (dotProduct z a) ^ (2 : ℕ) / q := by
    -- Expand the shifted quadratic form and substitute the minimizing coefficient `tau`.
    rw [LinearMap.map_add, hTauImage]
    calc
      dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde z + tau • a)
          = dotProduct z (Matrix.toEuclideanLin Btilde z) +
              tau * dotProduct z a +
              tau * dotProduct sTilde (Matrix.toEuclideanLin Btilde z) +
              tau ^ (2 : ℕ) * q := by
                simp [a, q, dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct,
                  pow_two]
                ring_nf
      _ = dotProduct z (Matrix.toEuclideanLin Btilde z) +
            2 * tau * dotProduct z a + tau ^ (2 : ℕ) * q := by
              rw [hSymmEval]
              ring
      _ = dotProduct z (Matrix.toEuclideanLin Btilde z) - (dotProduct z a) ^ (2 : ℕ) / q := by
            simp [tau]
            field_simp [hq]
            ring_nf
  exact hBase.trans hShift.symm

/-- Helper for Theorem 5 4 15: the self-secant defect annihilates the secant direction, so its
quadratic form depends only on the orthogonal projection away from `s̃`. -/
private theorem bfgsSelfSecantCurrentError_reduceToOrthogonal_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hsTilde : sTilde ≠ 0)
    (z : Point) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    let c : ℝ := dotProduct z sTilde / (‖sTilde‖ ^ (2 : ℕ))
    let z0 : Point := z - c • sTilde
    dotProduct z (Matrix.toEuclideanLin (H - 1) z) =
      dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0) := by
  dsimp
  set H : MatrixN := bfgsHessianUpdate Btilde sTilde sTilde
  let c : ℝ := dotProduct z sTilde / (‖sTilde‖ ^ (2 : ℕ))
  let z0 : Point := z - c • sTilde
  have hStep :=
    bfgsSelfSecantFixesStep_local Btilde hBtilde sTilde hQuadraticPos hsTilde
  have hHsymm : H.IsSymm := by
    simpa [H] using hStep.1
  have hHs : Matrix.toEuclideanLin H sTilde = sTilde := by
    simpa [H] using hStep.2
  have hDotSelf :
      dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    -- The orthogonal projection coefficient uses the Euclidean squared norm in the denominator.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hz0 : dotProduct z0 sTilde = 0 := by
    -- Remove the `s̃` component so only the orthogonal complement remains.
    simp [z0, c, hDotSelf, hsTilde]
  have hSplit : z = z0 + c • sTilde := by
    -- The vector is exactly its orthogonal component plus the `s̃`-direction part.
    simp [z0, c]
  have hHswap (u v : Point) :
      dotProduct u (Matrix.toEuclideanLin H v) =
        dotProduct v (Matrix.toEuclideanLin H u) := by
    calc
      dotProduct u (Matrix.toEuclideanLin H v)
          = Matrix.vecMul u H ⬝ᵥ v := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.dotProduct_mulVec]
      _ = dotProduct (Matrix.toEuclideanLin H u) v := by
            have hVecMul : Matrix.vecMul u H = Matrix.toEuclideanLin H u := by
              simpa [hHsymm.eq, Matrix.toEuclideanLin, Matrix.toLpLin_apply] using
                Matrix.vecMul_transpose H u
            simpa [dotProduct, hVecMul]
      _ = dotProduct v (Matrix.toEuclideanLin H u) := by
            rw [dotProduct_comm]
  have hCross :
      dotProduct z0 (Matrix.toEuclideanLin (H - 1) (c • sTilde)) = 0 := by
    calc
      dotProduct z0 (Matrix.toEuclideanLin (H - 1) (c • sTilde))
          = c * (dotProduct z0 (Matrix.toEuclideanLin H sTilde) - dotProduct z0 sTilde) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
                dotProduct_smul, smul_dotProduct]
      _ = c * (dotProduct z0 sTilde - dotProduct z0 sTilde) := by
            rw [hHs]
      _ = 0 := by ring
  have hCross' :
      dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) z0) = 0 := by
    calc
      dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) z0)
          = c * (dotProduct sTilde (Matrix.toEuclideanLin H z0) - dotProduct sTilde z0) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
                dotProduct_smul]
              ring
      _ = c * (dotProduct z0 (Matrix.toEuclideanLin H sTilde) - dotProduct z0 sTilde) := by
            rw [hHswap]
            rw [dotProduct_comm sTilde z0]
      _ = c * (dotProduct z0 sTilde - dotProduct z0 sTilde) := by
            rw [hHs]
      _ = 0 := by ring
  have hDiag :
      dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) (c • sTilde)) = 0 := by
    calc
      dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) (c • sTilde))
          = c ^ (2 : ℕ) *
              (dotProduct sTilde (Matrix.toEuclideanLin H sTilde) - dotProduct sTilde sTilde) := by
                simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec,
                  dotProduct_smul, smul_dotProduct, pow_two]
                ring
      _ = c ^ (2 : ℕ) * (dotProduct sTilde sTilde - dotProduct sTilde sTilde) := by
            rw [hHs]
      _ = 0 := by ring
  calc
    dotProduct z (Matrix.toEuclideanLin (H - 1) z)
        = dotProduct (z0 + c • sTilde) (Matrix.toEuclideanLin (H - 1) (z0 + c • sTilde)) := by
            rw [hSplit]
    _ = dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0) +
          dotProduct z0 (Matrix.toEuclideanLin (H - 1) (c • sTilde)) +
          dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) z0) +
          dotProduct (c • sTilde) (Matrix.toEuclideanLin (H - 1) (c • sTilde)) := by
            simp [LinearMap.map_add, dotProduct_add, add_dotProduct, add_assoc]
            ring_nf
    _ = dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0) := by
          rw [hCross, hCross', hDiag]
          ring

/-- Helper for Theorem 5 4 15: on the orthogonal complement of `s̃`, the self-secant defect is
controlled by the current defect. -/
private theorem bfgsSelfSecantOrthogonalCurrentErrorBand_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (hBtildePos : Btilde.PosDef)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hsTilde : sTilde ≠ 0)
    {z : Point}
    (hz : dotProduct z sTilde = 0) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    let E := Btilde - 1
    |dotProduct z (Matrix.toEuclideanLin (H - 1) z)| ≤ ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
  dsimp
  set H : MatrixN := bfgsHessianUpdate Btilde sTilde sTilde
  set E : MatrixN := Btilde - 1
  let a : Point := Matrix.toEuclideanLin Btilde sTilde
  let q : ℝ := dotProduct sTilde a
  let tau : ℝ := -(dotProduct z a) / q
  have hq : q ≠ 0 := by
    simpa [a, q] using hQuadraticPos.ne'
  have hWform :
      dotProduct z (Matrix.toEuclideanLin H z) =
        dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) := by
    -- Switch from the self-secant update to the shifted current quadratic form.
    simpa [H, a, q, tau] using
      bfgsSelfSecantOrthogonalQuadraticForm_local
        Btilde hBtilde sTilde hQuadraticPos hz
  have hBase :
      dotProduct z (Matrix.toEuclideanLin H z) =
        dotProduct z (Matrix.toEuclideanLin Btilde z) -
          (dotProduct z a) ^ (2 : ℕ) / q := by
    -- The same orthogonal slice also exposes the explicit nonnegative correction term.
    simpa [H, a, q] using
      bfgsSelfSecantOrthogonalBase_local
        Btilde hBtilde sTilde hQuadraticPos hz
  have hWorth :
      dotProduct z (tau • sTilde) = 0 := by
    rw [dotProduct_smul]
    simp [tau, hz]
  have hWorthInner : inner ℝ z (tau • sTilde) = 0 := by
    rw [← dotProduct_eq_inner_rev]
    simpa [dotProduct_comm] using hWorth
  have hWnorm :
      ‖z + tau • sTilde‖ ^ (2 : ℕ) = ‖z‖ ^ (2 : ℕ) + ‖tau • sTilde‖ ^ (2 : ℕ) := by
    -- The shifted vector keeps the orthogonal split between `z` and `s̃`.
    simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hWorthInner
  have hz_le_w : ‖z‖ ^ (2 : ℕ) ≤ ‖z + tau • sTilde‖ ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ‖tau • sTilde‖]
  have hCurrent_z :
      dotProduct z (Matrix.toEuclideanLin Btilde z) =
        ‖z‖ ^ (2 : ℕ) + dotProduct z (Matrix.toEuclideanLin E z) := by
    -- Rewrite the current quadratic form through `B̃ = 1 + E`.
    have hDecomp : Btilde = E + 1 := by
      subst E
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have hOne :
        dotProduct z (Matrix.toEuclideanLin (1 : MatrixN) z) = ‖z‖ ^ (2 : ℕ) := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq] using
        (EuclideanSpace.real_norm_sq_eq z).symm
    calc
      dotProduct z (Matrix.toEuclideanLin Btilde z)
          = dotProduct z (Matrix.toEuclideanLin (E + 1) z) := by rw [hDecomp]
      _ = dotProduct z (Matrix.toEuclideanLin E z) +
            dotProduct z (Matrix.toEuclideanLin (1 : MatrixN) z) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec, dotProduct_add]
      _ = ‖z‖ ^ (2 : ℕ) + dotProduct z (Matrix.toEuclideanLin E z) := by
            rw [hOne]
            ring
  have hCurrent_w :
      dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) =
        ‖z + tau • sTilde‖ ^ (2 : ℕ) +
          dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin E (z + tau • sTilde)) := by
    -- The same rewrite applies to the shifted vector used in the lower bound.
    have hDecomp : Btilde = E + 1 := by
      subst E
      simp [sub_eq_add_neg, add_comm, add_left_comm, add_assoc]
    have hOne :
        dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin (1 : MatrixN) (z + tau • sTilde)) =
          ‖z + tau • sTilde‖ ^ (2 : ℕ) := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq] using
        (EuclideanSpace.real_norm_sq_eq (z + tau • sTilde)).symm
    calc
      dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde))
          = dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin (E + 1) (z + tau • sTilde)) := by
              rw [hDecomp]
      _ = dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin E (z + tau • sTilde)) +
            dotProduct (z + tau • sTilde)
              (Matrix.toEuclideanLin (1 : MatrixN) (z + tau • sTilde)) := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.add_mulVec, dotProduct_add]
      _ = ‖z + tau • sTilde‖ ^ (2 : ℕ) +
            dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin E (z + tau • sTilde)) := by
            rw [hOne]
            ring
  have hCurrentUpper :
      dotProduct z (Matrix.toEuclideanLin H z) ≤ (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) := by
    -- Drop the explicit nonnegative correction term, then bound the current defect by `‖E‖`.
    have hEbound := matrixQuadratic_abs_le_opNorm_local E z
    have hCorrNonneg : 0 ≤ (dotProduct z a) ^ (2 : ℕ) / q := by
      exact div_nonneg (sq_nonneg _) (by simpa [a, q] using hQuadraticPos.le)
    have hCurrentUpperB :
        dotProduct z (Matrix.toEuclideanLin Btilde z) ≤ (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) := by
      have hRight :
          dotProduct z (Matrix.toEuclideanLin E z) ≤ ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
        exact (abs_le.mp hEbound).2
      calc
        dotProduct z (Matrix.toEuclideanLin Btilde z)
            = ‖z‖ ^ (2 : ℕ) + dotProduct z (Matrix.toEuclideanLin E z) := hCurrent_z
        _ ≤ ‖z‖ ^ (2 : ℕ) + ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
              gcongr
        _ = (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) := by ring
    calc
      dotProduct z (Matrix.toEuclideanLin H z)
          = dotProduct z (Matrix.toEuclideanLin Btilde z) -
              (dotProduct z a) ^ (2 : ℕ) / q := hBase
      _ ≤ dotProduct z (Matrix.toEuclideanLin Btilde z) := by
            linarith
      _ ≤ (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) := hCurrentUpperB
  have hCurrentLower :
      (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) ≤ dotProduct z (Matrix.toEuclideanLin H z) := by
    -- Compare the shifted quadratic form with the current defect on `z + τ • s̃`, then use the
    -- orthogonal decomposition.
    have hHposDef : H.PosDef := by
      have hSelfPos : 0 < dotProduct sTilde sTilde := by
        rw [show dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) by
          simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm]
        exact pow_pos (norm_pos_iff.mpr hsTilde) 2
      have hEqH : H = dfpInverseUpdate Btilde sTilde sTilde := by
        simp [H, bfgsHessianUpdate_eq_dfpInverseUpdate_swapped_local Btilde hBtilde sTilde sTilde]
      exact hEqH ▸
        dfpInverseUpdate_posDef_of_posDef_of_curvature_local
          Btilde
          hBtildePos
          sTilde
          sTilde
          hSelfPos
    have hEbound := matrixQuadratic_abs_le_opNorm_local E (z + tau • sTilde)
    have hCurrentLowerB :
        (1 - ‖E‖) * ‖z + tau • sTilde‖ ^ (2 : ℕ) ≤
          dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) := by
      have hLeft :
          -‖E‖ * ‖z + tau • sTilde‖ ^ (2 : ℕ) ≤
            dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin E (z + tau • sTilde)) := by
        simpa [neg_mul] using (abs_le.mp hEbound).1
      calc
        (1 - ‖E‖) * ‖z + tau • sTilde‖ ^ (2 : ℕ)
            = ‖z + tau • sTilde‖ ^ (2 : ℕ) - ‖E‖ * ‖z + tau • sTilde‖ ^ (2 : ℕ) := by ring
        _ ≤ ‖z + tau • sTilde‖ ^ (2 : ℕ) +
              dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin E (z + tau • sTilde)) := by
                linarith
        _ = dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) := by
              rw [hCurrent_w]
    by_cases hEnorm : ‖E‖ ≤ 1
    · have hCoeffNonneg : 0 ≤ 1 - ‖E‖ := by linarith
      have hzToW :
          (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) ≤ (1 - ‖E‖) * ‖z + tau • sTilde‖ ^ (2 : ℕ) := by
        exact mul_le_mul_of_nonneg_left hz_le_w hCoeffNonneg
      calc
        (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) ≤ (1 - ‖E‖) * ‖z + tau • sTilde‖ ^ (2 : ℕ) := hzToW
        _ ≤ dotProduct (z + tau • sTilde) (Matrix.toEuclideanLin Btilde (z + tau • sTilde)) :=
              hCurrentLowerB
        _ = dotProduct z (Matrix.toEuclideanLin H z) := by rw [← hWform]
    · have hCoeffNonpos : (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) ≤ 0 := by
        have hCoeffNeg : 1 - ‖E‖ < 0 := by linarith
        nlinarith [sq_nonneg ‖z‖]
      have hHz_nonneg : 0 ≤ dotProduct z (Matrix.toEuclideanLin H z) := by
        by_cases hzzero : z = 0
        · simp [hzzero]
        · have hzne : z.ofLp ≠ 0 := by simpa using hzzero
          exact (hHposDef.dotProduct_mulVec_pos hzne).le
      exact le_trans hCoeffNonpos hHz_nonneg
  have hRquad :
      dotProduct z (Matrix.toEuclideanLin (H - 1) z) =
        dotProduct z (Matrix.toEuclideanLin H z) - ‖z‖ ^ (2 : ℕ) := by
    -- Rewrite the defect quadratic form after subtracting the identity.
    have hOne : dotProduct z (Matrix.toEuclideanLin (1 : MatrixN) z) = ‖z‖ ^ (2 : ℕ) := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, sq] using
        (EuclideanSpace.real_norm_sq_eq z).symm
    have hOne' : z.ofLp ⬝ᵥ Matrix.mulVec (1 : MatrixN) z.ofLp = ‖z‖ ^ (2 : ℕ) := by
      simpa [Matrix.toEuclideanLin, Matrix.toLpLin_apply] using hOne
    change z.ofLp ⬝ᵥ (H - 1).mulVec z.ofLp = z.ofLp ⬝ᵥ H.mulVec z.ofLp - ‖z‖ ^ (2 : ℕ)
    rw [Matrix.sub_mulVec, dotProduct_sub, hOne']
  have hUpperR :
      dotProduct z (Matrix.toEuclideanLin (H - 1) z) ≤ ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
    have hSub := sub_le_sub_right hCurrentUpper (‖z‖ ^ (2 : ℕ))
    have hEqUpper :
        (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) - ‖z‖ ^ (2 : ℕ) = ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
      ring
    calc
      dotProduct z (Matrix.toEuclideanLin (H - 1) z)
          = dotProduct z (Matrix.toEuclideanLin H z) - ‖z‖ ^ (2 : ℕ) := hRquad
      _ ≤ (1 + ‖E‖) * ‖z‖ ^ (2 : ℕ) - ‖z‖ ^ (2 : ℕ) := hSub
      _ = ‖E‖ * ‖z‖ ^ (2 : ℕ) := hEqUpper
  have hLowerR :
      -(‖E‖ * ‖z‖ ^ (2 : ℕ)) ≤ dotProduct z (Matrix.toEuclideanLin (H - 1) z) := by
    have hSub := sub_le_sub_right hCurrentLower (‖z‖ ^ (2 : ℕ))
    have hEqLower :
        -(‖E‖ * ‖z‖ ^ (2 : ℕ)) = (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) - ‖z‖ ^ (2 : ℕ) := by
      ring
    calc
      -(‖E‖ * ‖z‖ ^ (2 : ℕ))
          = (1 - ‖E‖) * ‖z‖ ^ (2 : ℕ) - ‖z‖ ^ (2 : ℕ) := hEqLower
      _ ≤ dotProduct z (Matrix.toEuclideanLin H z) - ‖z‖ ^ (2 : ℕ) := hSub
      _ = dotProduct z (Matrix.toEuclideanLin (H - 1) z) := by
            exact hRquad.symm
  exact abs_le.mpr ⟨hLowerR, hUpperR⟩

/-- Helper for Theorem 5 4 15: the self-secant current-error quadratic form is bounded by the
ambient current defect on every direction. -/
private theorem bfgsSelfSecantCurrentErrorBand_local
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (hBtildePos : Btilde.PosDef)
    (sTilde : Point)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde))
    (hsTilde : sTilde ≠ 0)
    (z : Point) :
    let H := bfgsHessianUpdate Btilde sTilde sTilde
    let E := Btilde - 1
    |dotProduct z (Matrix.toEuclideanLin (H - 1) z)| ≤ ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
  dsimp
  set H : MatrixN := bfgsHessianUpdate Btilde sTilde sTilde
  set E : MatrixN := Btilde - 1
  let c : ℝ := dotProduct z sTilde / (‖sTilde‖ ^ (2 : ℕ))
  let z0 : Point := z - c • sTilde
  have hStep :=
    bfgsSelfSecantFixesStep_local Btilde hBtilde sTilde hQuadraticPos hsTilde
  have hHs : Matrix.toEuclideanLin H sTilde = sTilde := by
    simpa [H] using hStep.2
  have hRs :
      Matrix.toEuclideanLin (H - 1) sTilde = 0 := by
    -- Subtract the identity only after using that the self-secant update fixes `s̃`.
    calc
      Matrix.toEuclideanLin (H - 1) sTilde
          = Matrix.toEuclideanLin H sTilde - Matrix.toEuclideanLin (1 : MatrixN) sTilde := by
              simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.sub_mulVec]
      _ = sTilde - sTilde := by simp [hHs]
      _ = 0 := by simp
  have hDotSelf :
      dotProduct sTilde sTilde = ‖sTilde‖ ^ (2 : ℕ) := by
    -- The orthogonal projection coefficient uses the Euclidean squared norm in the denominator.
    simpa [dotProduct, sq] using (EuclideanSpace.real_norm_sq_eq sTilde).symm
  have hz0 : dotProduct z0 sTilde = 0 := by
    -- Remove the `s̃` component so only the orthogonal complement remains.
    simp [z0, c, hDotSelf, hsTilde]
  have hSplit : z = z0 + c • sTilde := by
    -- The vector is exactly its orthogonal component plus the `s̃`-direction part.
    simp [z0, c]
  have hReduce :
      dotProduct z (Matrix.toEuclideanLin (H - 1) z) =
        dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0) := by
    -- The defect annihilates `s̃`, so only the orthogonal component contributes.
    simpa [H, c, z0] using
      bfgsSelfSecantCurrentError_reduceToOrthogonal_local
        Btilde
        hBtilde
        sTilde
        hQuadraticPos
        hsTilde
        z
  have hOrth :
      dotProduct z0 (c • sTilde) = 0 := by
    rw [dotProduct_smul]
    simp [hz0]
  have hOrthInner : inner ℝ z0 (c • sTilde) = 0 := by
    rw [← dotProduct_eq_inner_rev]
    simpa [dotProduct_comm] using hOrth
  have hNormSplit :
      ‖z‖ ^ (2 : ℕ) = ‖z0‖ ^ (2 : ℕ) + ‖c • sTilde‖ ^ (2 : ℕ) := by
    -- Orthogonality converts the decomposition into a Pythagorean identity.
    rw [hSplit]
    simpa [pow_two] using norm_add_sq_eq_norm_sq_add_norm_sq_real hOrthInner
  have hz0_norm_le : ‖z0‖ ^ (2 : ℕ) ≤ ‖z‖ ^ (2 : ℕ) := by
    nlinarith [sq_nonneg ‖c • sTilde‖]
  have hOrthBand :
      |dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0)| ≤ ‖E‖ * ‖z0‖ ^ (2 : ℕ) := by
    -- The orthogonal component is bounded by the theorem-local orthogonal estimate.
    simpa [H, E] using
      bfgsSelfSecantOrthogonalCurrentErrorBand_local
        Btilde
        hBtilde
        hBtildePos
        sTilde
        hQuadraticPos
        hsTilde
        (z := z0)
        hz0
  calc
    |dotProduct z (Matrix.toEuclideanLin (H - 1) z)|
        = |dotProduct z0 (Matrix.toEuclideanLin (H - 1) z0)| := by
            rw [hReduce]
    _ ≤ ‖E‖ * ‖z0‖ ^ (2 : ℕ) := hOrthBand
    _ ≤ ‖E‖ * ‖z‖ ^ (2 : ℕ) := by
          gcongr

/-- Helper for Theorem 5 4 15: a symmetric matrix is controlled by any uniform quadratic-form
bound on its Euclidean action. -/
private theorem symmOpNorm_le_of_quadraticBound_local
    {R : MatrixN}
    {C : ℝ}
    (hRsymm : R.IsSymm)
    (hC : 0 ≤ C)
    (hQuad :
      ∀ z : Point, |dotProduct z (Matrix.toEuclideanLin R z)| ≤ C * ‖z‖ ^ (2 : ℕ)) :
    ‖R‖ ≤ C := by
  let T : Point →L[ℝ] Point :=
    (Matrix.toEuclideanCLM : MatrixN ≃⋆ₐ[ℝ] Point →L[ℝ] Point) R
  have hTsymm : T.IsSymmetric := by
    -- Convert the matrix symmetry to the operator symmetry expected by the Rayleigh theorem.
    have hHerm : R.IsHermitian := by
      simpa [Matrix.isHermitian_iff_isSymm] using hRsymm
    change (Matrix.toEuclideanLin R).IsSymmetric
    exact (Matrix.isSymmetric_toEuclideanLin_iff (A := R)).2 hHerm
  have hQuadT :
      ∀ z : Point, |inner ℝ z (T z)| ≤ C * ‖z‖ ^ (2 : ℕ) := by
    intro z
    rw [show inner ℝ z (T z) = dotProduct z (Matrix.toEuclideanLin R z) by
      simpa [T] using Matrix.inner_toEuclideanCLM R z z]
    exact hQuad z
  have hNormT : ‖T‖ ≤ C := by
    rw [T.norm_eq_iSup_rayleighQuotient hTsymm]
    refine ciSup_le ?_
    intro z
    by_cases hz : z = 0
    · simp [ContinuousLinearMap.rayleighQuotient, hz, hC]
    · have hzsq_pos : 0 < ‖z‖ ^ (2 : ℕ) := by
        exact pow_pos (norm_pos_iff.mpr hz) 2
      have hDiv :
          |inner ℝ z (T z)| / (‖z‖ ^ (2 : ℕ)) ≤ C := by
        exact (div_le_iff₀ hzsq_pos).2 (by simpa [mul_assoc] using hQuadT z)
      -- Rewrite the Rayleigh quotient in the exact quadratic-form spelling controlled by `hQuad`.
      simpa [T, ContinuousLinearMap.rayleighQuotient,
        ContinuousLinearMap.reApplyInnerSelf_apply, real_inner_comm, abs_div, Real.norm_eq_abs,
        abs_of_pos hzsq_pos] using hDiv
  rw [← Matrix.l2_opNorm_toEuclideanCLM R]
  simpa [T] using hNormT

/-- Helper for Theorem 5 4 15: after subtracting the exact normalized secant tail, the
remaining frozen active-stage defect should be controlled only by the current defect. -/
private theorem dfpStoppingTailSubtractedCurrentErrorBound_local
    {βk : ℝ}
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (hBtildePos : Btilde.PosDef)
    (sTilde yTilde : Point)
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hSecantPos : 0 < dotProduct sTilde yTilde)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)) :
    let E : MatrixN := Btilde - 1
    ‖bfgsHessianUpdate Btilde sTilde yTilde - 1 -
        ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
          (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde)‖ ≤
      ‖E‖ := by
  dsimp
  let E : MatrixN := Btilde - 1
  have hTailRewrite :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 -
          ((dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
            (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde) =
        bfgsHessianUpdate Btilde sTilde sTilde - 1 := by
    -- Route correction: normalize first to the exact self-secant slice, so the remaining
    -- frontier is a `yTilde`-free current-matrix estimate.
    simpa using
      bfgsTailSubtractedDefect_eq_selfSecantDefect_local
        Btilde
        hBtilde
        sTilde
        yTilde
        hQuadraticPos
        hsTilde
  -- TODO: prove the current-error-only bound
  -- `‖bfgsHessianUpdate Btilde sTilde sTilde - 1‖ ≤ ‖Btilde - 1‖`
  -- by a theorem-local compression/Rayleigh argument on the exact self-secant slice:
  -- the symmetric remainder fixes `sTilde`, reduces to the orthogonal complement, and should be
  -- compared there with the current defect `E = Btilde - 1`.
  rw [hTailRewrite]
  have hStep :=
    bfgsSelfSecantFixesStep_local Btilde hBtilde sTilde hQuadraticPos hsTilde
  have hRsymm : (bfgsHessianUpdate Btilde sTilde sTilde - 1).IsSymm := by
    -- The self-secant remainder is symmetric before applying the Rayleigh norm bridge.
    exact hStep.1.sub Matrix.isSymm_one
  -- Route correction: after the exact tail cancellation, close the norm estimate through the
  -- self-secant quadratic-form bound rather than replaying the old `ỹ`-dependent remainder route.
  exact
    symmOpNorm_le_of_quadraticBound_local
      hRsymm
      (norm_nonneg E)
      (by
        intro z
        simpa [E] using
          bfgsSelfSecantCurrentErrorBand_local
            Btilde
            hBtilde
            hBtildePos
            sTilde
            hQuadraticPos
            hsTilde
            z)

/-- Helper for Theorem 5 4 15: the repaired stage coefficient `5` is absorbed by the theorem-local
point-budget coefficient `10` once the point error contracts by one half. -/
private theorem dfpStoppingCoupledBudgetAbsorb_local
    {Γ0 defectCur defectNext errCur errNext : ℝ}
    (hΓ0 : 0 ≤ Γ0)
    (herrCur : 0 ≤ errCur)
    (herrNext : 0 ≤ errNext)
    (hhalf : errNext ≤ (1 / 2 : ℝ) * errCur)
    (hWeightedSucc : defectNext ≤ defectCur + 5 * Γ0 * errCur) :
    defectNext + 10 * Γ0 * errNext ≤ defectCur + 10 * Γ0 * errCur := by
  -- The repaired coupled budget spends `5 * Γ0 * errCur` on the matrix defect and reserves the
  -- remaining `5 * Γ0 * errCur` to absorb the half-rate point contraction.
  nlinarith

/-- Helper for Theorem 5 4 15: on the frozen active PosDef stage, the full normalized BFGS
defect is bounded by the current defect plus the coarse `5 * βk` secant tail. -/
private theorem dfpStoppingExplicitStageCurrentErrorBound_local
    {βk : ℝ}
    (Btilde : MatrixN)
    (hBtilde : Btilde.IsSymm)
    (hBtildePos : Btilde.PosDef)
    (sTilde yTilde : Point)
    (hβk : βk ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hres : ‖yTilde - sTilde‖ ≤ βk * ‖sTilde‖)
    (hsTilde : sTilde ≠ 0)
    (hSecantPos : 0 < dotProduct sTilde yTilde)
    (hQuadraticPos : 0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde)) :
    let E : MatrixN := Btilde - 1
    ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖ ≤ ‖E‖ + 5 * βk := by
  dsimp
  set E : MatrixN := Btilde - 1
  let tail : MatrixN :=
    (dotProduct sTilde yTilde)⁻¹ • Matrix.vecMulVec yTilde yTilde -
      (‖sTilde‖ ^ (2 : ℕ))⁻¹ • Matrix.vecMulVec sTilde sTilde
  have hTailBound : ‖tail‖ ≤ 5 * βk := by
    -- The exact normalized secant tail is already `O(βk)` on the one-third surface.
    simpa [tail] using
      dfpStoppingNormalizedSecantTailBound_local
        hβk
        hres
        hsTilde
        hSecantPos
  have hRemainderBound :
      ‖bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail‖ ≤ ‖E‖ := by
    -- Route correction: spend the exact secant tail additively, and leave only the
    -- tail-subtracted remainder as the live matrix-only blocker.
    simpa [tail, E] using
      dfpStoppingTailSubtractedCurrentErrorBound_local
        (βk := βk)
        Btilde
        hBtilde
        hBtildePos
        sTilde
        yTilde
        hβk
        hres
        hsTilde
        hSecantPos
        hQuadraticPos
  have hDecomp :
      bfgsHessianUpdate Btilde sTilde yTilde - 1 =
        (bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail) + tail := by
    -- Repackage the full defect into the tail-subtracted remainder plus the exact secant tail.
    abel_nf
  have hNormDecomp :
      ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖ =
        ‖(bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail) + tail‖ := by
    exact congrArg (fun M : MatrixN ↦ ‖M‖) hDecomp
  calc
    ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖
        = ‖(bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail) + tail‖ := hNormDecomp
    _ ≤ ‖bfgsHessianUpdate Btilde sTilde yTilde - 1 - tail‖ + ‖tail‖ := by
          exact norm_add_le _ _
    _ ≤ ‖E‖ + 5 * βk := by
          gcongr

/-- Helper for Theorem 5 4 15: the remaining raw active-stage frontier is one theorem-local
weighted coupled successor estimate on the target file's operator-norm surface. -/
private theorem dfpStoppingExplicitStageCoupledSucc_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    (hΓ0 : 0 ≤ Γ0)
    (hGammaDom : h.γ ≤ Γ0)
    (hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0)
    {stageCoeff δStage ρInv ξ : ℝ}
    (hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff)
    (hStageCoeff_one : 1 ≤ stageCoeff)
    (hδc_nonneg : 0 ≤ δc)
    (hδStage : δStage = stageCoeff * δc)
    (hInvRadius : 2 * δStage < ρInv)
    (hInvBound :
      ∀ ⦃B : Operator⦄,
        ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρInv →
        ‖B.inverse‖ ≤ ξ)
    (hξ_pos : 0 < ξ)
    (hδStage_le : δStage ≤ 3 / (26 * ξ))
    {x : Point} {B Bnext : Operator}
    (hx : x ∈ Metric.ball h.xStar ρ)
    (hbudget :
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix B - dfpReferenceHessian h) +
        10 * Γ0 * ‖x - h.xStar‖ ≤
      2 * δc)
    (hBpos : (operatorToMatrix B).PosDef)
    (hgrad : gradient f x ≠ 0)
    (hBnext :
      Bnext =
        matrixToOperator
          (dfpHessianUpdate
            (operatorToMatrix B)
            (quasiNewtonNextIterate (gradient f) x B - x)
            (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))) :
    quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ ∧
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ ∧
      (operatorToMatrix Bnext).PosDef ∧
      dfpSqrtWeightedMatrixNorm
          (dfpReferenceHessian h)
          (operatorToMatrix Bnext - dfpReferenceHessian h) +
        10 * Γ0 * ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
      2 * δc := by
  -- Route correction: the previous support-file theorem lived on a Frobenius-weighted surface
  -- that no longer matches the direct seeded-orbit proof. The only remaining frontier is the
  -- explicit active weighted-budget closure on raw stopping-aware PosDef stage data
  -- `(x, B, Bnext)`, with the one-third coefficient and half-rate point contraction carried on
  -- the theorem surface instead of being hidden inside the old sigma-support owner.
  have hdom :
      (x, B) ∈
        dfpStoppingPosDefCoupledDom_local
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc := ⟨hx, hbudget⟩
  rcases
      dfpStoppingReachableControlInputs_local
        (h := h)
        (hΓ0_nonneg := hΓ0)
        (hGammaDom := hGammaDom)
        (hTubeCoeff := hTubeCoeff)
        (hStageCoeff_one := hStageCoeff_one)
        (hδc_nonneg := hδc_nonneg)
        (hδStage := hδStage)
        (hInvRadius := hInvRadius)
        (hInvBound := hInvBound)
        hdom with
    ⟨hBclose, hGammaCurrent, hinv⟩
  rcases
      dfpStoppingExplicitStageData_of_posDef_local
        (h := h)
        (ρ := ρ)
        (ξ := ξ)
        (δ := δStage)
        (hρ_pos := hρ_pos)
        (hρle := hρle)
        (hOneThirdBall := hOneThirdBall)
        (hcurvBall := hcurvBall)
        (hx := hx)
        (hBclose := hBclose)
        (hBpos := hBpos)
        (hξ_pos := hξ_pos)
        (hinv := hinv)
        (hGammaCurrent := hGammaCurrent)
        (hδ_le := hδStage_le)
        (hgrad := hgrad)
        (hBnext := hBnext) with
    ⟨hxnext, hhalf, hBnextPos, hSigmaPkg⟩
  set Gstar : MatrixN := dfpReferenceHessian h
  set S : MatrixN := CFC.sqrt Gstar
  set Btilde : MatrixN := S⁻¹ * operatorToMatrix B * S⁻¹
  set s : Point := quasiNewtonNextIterate (gradient f) x B - x
  set sTilde : Point := Matrix.toEuclideanLin S s
  set yTilde : Point :=
    Matrix.toEuclideanLin S⁻¹
      (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x)
  let βk : ℝ :=
    ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar
  have hStageData :
      Btilde.PosDef ∧
        Btilde.IsSymm ∧
        sTilde ≠ 0 ∧
        0 < dotProduct sTilde yTilde ∧
        0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := by
    -- Freeze the normalized active-stage denominators before the final weighted-closing
    -- inequality, so the remaining blocker is only the matrix estimate itself.
    simpa [Gstar, S, Btilde, s, sTilde, yTilde, βk] using
      dfpStoppingExplicitStageDenominators_local
        (h := h)
        (x := x)
        (B := B)
        hBpos
        hgrad
        hSigmaPkg
  have hBtildePos : Btilde.PosDef := hStageData.1
  have hBtildeSymm : Btilde.IsSymm := hStageData.2.1
  have hsTildeNe : sTilde ≠ 0 := hStageData.2.2.1
  have hSecantPos : 0 < dotProduct sTilde yTilde := hStageData.2.2.2.1
  have hQuadraticPos :
      0 < dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) := hStageData.2.2.2.2
  have hρne : dotProduct sTilde yTilde ≠ 0 := hSecantPos.ne'
  have hqne :
      dotProduct sTilde (Matrix.toEuclideanLin Btilde sTilde) ≠ 0 := hQuadraticPos.ne'
  have hCurrentDefectNorm :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B - Gstar) = ‖Btilde - 1‖ := by
    -- Normalize the current weighted defect once so the remaining frontier lives entirely on the
    -- frozen operator stage.
    simpa [Gstar, S, Btilde] using
      dfpStoppingExplicitStageCurrentDefectNorm_local
        (h := h)
        (B := B)
  have hNextDefectNorm :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix Bnext - Gstar) =
        ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖ := by
    -- The same weighted normalization identifies the next defect with the frozen BFGS update.
    simpa [Gstar, S, Btilde, s, sTilde, yTilde] using
      dfpStoppingExplicitStageNextDefectNorm_local
        (h := h)
        (x := x)
        (B := B)
        (Bnext := Bnext)
        hBpos
        hBnext
  set E : MatrixN := Btilde - 1
  set a : Point := Matrix.toEuclideanLin Btilde sTilde
  have hBetaCurrent :
      βk ≤ Γ0 * ‖x - h.xStar‖ := by
    have hSigmaLe :
        dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar ≤ ‖x - h.xStar‖ :=
      dfpStoppingSigma_le_currentError_local hhalf
    -- Convert the stage-local `σ` tail to the current point error using the weighted
    -- coefficient domination fixed at the witness layer.
    calc
      βk
          = (‖S⁻¹‖ ^ (2 : ℕ) * h.γ) *
              dfpSigma x (quasiNewtonNextIterate (gradient f) x B) h.xStar := by
                simp [βk]
      _ ≤ (‖S⁻¹‖ ^ (2 : ℕ) * h.γ) * ‖x - h.xStar‖ := by
            gcongr
      _ ≤ Γ0 * ‖x - h.xStar‖ := by
            exact mul_le_mul_of_nonneg_right hWeightedGammaDom (norm_nonneg _)
  have hWeightedSucc :
      dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix Bnext - Gstar) ≤
        dfpSqrtWeightedMatrixNorm Gstar (operatorToMatrix B - Gstar) +
          5 * Γ0 * ‖x - h.xStar‖ := by
    -- Route correction: the theorem now consumes the direct full-defect current-error bound on
    -- the frozen stage, rather than stopping at the intermediate coupled block.
    rw [hNextDefectNorm, hCurrentDefectNorm]
    calc
      ‖bfgsHessianUpdate Btilde sTilde yTilde - 1‖
          ≤ ‖E‖ + 5 * βk := by
            simpa [E] using
              dfpStoppingExplicitStageCurrentErrorBound_local
                (βk := βk)
                Btilde
                hBtildeSymm
                hBtildePos
                sTilde
                yTilde
                hSigmaPkg.2
                hSigmaPkg.1
                hsTildeNe
                hSecantPos
                hQuadraticPos
      _ ≤ ‖E‖ + 5 * (Γ0 * ‖x - h.xStar‖) := by
            gcongr
      _ = ‖E‖ + 5 * Γ0 * ‖x - h.xStar‖ := by ring
  refine ⟨hxnext, hhalf, hBnextPos, ?_⟩
  -- Spend the repaired `5 * Γ0` stage increment together with the half-rate point contraction.
  exact
    (dfpStoppingCoupledBudgetAbsorb_local
      (hΓ0 := hΓ0)
      (herrCur := norm_nonneg (x - h.xStar))
      (herrNext := norm_nonneg _)
      (hhalf := hhalf)
      (hWeightedSucc := hWeightedSucc)).trans hbudget

/-- Helper for Theorem 5 4 15: the direct seeded-orbit route tracks the weighted coupled budget
together with positive definiteness of the current transported Jacobian matrix. -/
private def dfpStoppingReachablePosDefDom_local
    (xStar : Point) (DFstar : Operator) (Γ0 ρ δc : ℝ) :
    Set (Point × Operator) :=
  {p |
    p ∈ dfpStoppingPosDefCoupledDom_local xStar DFstar Γ0 ρ δc ∧
      (operatorToMatrix p.2).PosDef}

/-- Helper for Theorem 5 4 15: from one reachable positive-definite weighted-coupled state, the
stopping-aware DFP update can be chosen so that the next state stays reachable and the point
error contracts by one half. -/
private theorem dfpStoppingChosenOrbitStep_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    (hΓ0 : 0 ≤ Γ0)
    (hGammaDom : h.γ ≤ Γ0)
    (hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0)
    {stageCoeff δStage ρInv ξ : ℝ}
    (hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff)
    (hStageCoeff_one : 1 ≤ stageCoeff)
    (hδc_nonneg : 0 ≤ δc)
    (hδStage : δStage = stageCoeff * δc)
    (hInvRadius : 2 * δStage < ρInv)
    (hInvBound :
      ∀ ⦃B : Operator⦄,
        ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρInv →
        ‖B.inverse‖ ≤ ξ)
    (hξ_pos : 0 < ξ)
    (hδStage_le : δStage ≤ 3 / (26 * ξ))
    {x : Point} {B : Operator}
    (hdom :
      (x, B) ∈
        dfpStoppingReachablePosDefDom_local
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc) :
    ∃ Bnext,
      Bnext ∈ dfpStoppingUpdateFunction f x B ∧
      (quasiNewtonNextIterate (gradient f) x B, Bnext) ∈
        dfpStoppingReachablePosDefDom_local
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc ∧
      ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖x - h.xStar‖ := by
  rcases hdom with ⟨⟨hx, hbudget⟩, hBpos⟩
  by_cases hgrad : gradient f x = 0
  · have hxStar : x = h.xStar :=
      eq_xStar_of_gradient_eq_zero_on_curvatureBall h hρ_pos hcurvBall hx hgrad
    have hUpdate :
        B ∈ dfpStoppingUpdateFunction f x B := by
      -- On the stationary branch, the stopping-aware update set is the singleton `{B}`.
      exact
        (mem_dfpStoppingUpdateFunction_of_gradient_eq_zero
          (f := f)
          (x := x)
          (B := B)
          (Bnext := B)
          hgrad).2 rfl
    have hxnext :
        quasiNewtonNextIterate (gradient f) x B ∈ Metric.ball h.xStar ρ := by
      -- On the stationary branch, the next iterate is exactly `x = x*`.
      simpa [hxStar, quasiNewtonNextIterate, hgrad, h.gradient_eq_zero] using hx
    have hhalf :
        ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
          (1 / 2 : ℝ) * ‖x - h.xStar‖ := by
      -- The stationary step collapses to `x*`, so the half-rate bound is immediate.
      simpa [hxStar, quasiNewtonNextIterate, hgrad, h.gradient_eq_zero]
    have hnextBudget :
        dfpSqrtWeightedMatrixNorm
            (dfpReferenceHessian h)
            (operatorToMatrix B - dfpReferenceHessian h) +
          10 * Γ0 * ‖quasiNewtonNextIterate (gradient f) x B - h.xStar‖ ≤
        2 * δc := by
      have hRef :
          operatorToMatrix (fderiv ℝ (gradient f) h.xStar) = dfpReferenceHessian h := by
        -- Rewrite the frozen derivative back to the DFP reference-Hessian owner once.
        simpa using congrArg operatorToMatrix (dfpReferenceHessian_fderivGradient h).symm
      -- The coupled budget is unchanged because the stationary branch keeps the point fixed.
      simpa [quasiNewtonNextIterate, hgrad, hxStar, h.gradient_eq_zero, hRef] using hbudget
    refine ⟨B, hUpdate, ?_, hhalf⟩
    exact ⟨⟨hxnext, hnextBudget⟩, hBpos⟩
  · let Bactive : Operator :=
      matrixToOperator
        (dfpHessianUpdate
          (operatorToMatrix B)
          (quasiNewtonNextIterate (gradient f) x B - x)
          (gradient f (quasiNewtonNextIterate (gradient f) x B) - gradient f x))
    have hUpdate :
        Bactive ∈ dfpStoppingUpdateFunction f x B := by
      -- On the active branch, the stopping-aware update set is again the explicit DFP
      -- singleton.
      exact
        (mem_dfpStoppingUpdateFunction_of_gradient_ne_zero
          (f := f)
          (x := x)
          (B := B)
          (Bnext := Bactive)
          hgrad).2 rfl
    rcases
        dfpStoppingExplicitStageCoupledSucc_local
          (h := h)
          (hρ_pos := hρ_pos)
          (hρle := hρle)
          (hOneThirdBall := hOneThirdBall)
          (hcurvBall := hcurvBall)
          (hΓ0 := hΓ0)
          (hGammaDom := hGammaDom)
          (hWeightedGammaDom := hWeightedGammaDom)
          (hTubeCoeff := hTubeCoeff)
          (hStageCoeff_one := hStageCoeff_one)
          (hδc_nonneg := hδc_nonneg)
          (hδStage := hδStage)
          (hInvRadius := hInvRadius)
          (hInvBound := hInvBound)
          (hξ_pos := hξ_pos)
          (hδStage_le := hδStage_le)
          (hx := hx)
          (hbudget := hbudget)
          (hBpos := hBpos)
          (hgrad := hgrad)
          (hBnext := rfl) with
      ⟨hxnext, hhalf, hBnextPos, hnextBudget⟩
    refine ⟨Bactive, hUpdate, ?_, hhalf⟩
    exact ⟨⟨hxnext, hnextBudget⟩, hBnextPos⟩

/-- Helper for Theorem 5 4 15: once a small seed lies in the weighted coupled domain and starts
with a positive-definite transported Jacobian matrix, direct recursion on the stopping-aware
update rule builds a Jacobian orbit that stays in the Lyapunov domain and converges linearly. -/
private theorem dfpStoppingExplicitOrbit_of_smallPosDefSeed_local
    {D : Set Point} {f : Point → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    {Γ0 ρ δc : ℝ}
    (hρ_pos : 0 < ρ)
    (hρle : ρ ≤ h.ε)
    (hδc_pos : 0 < δc)
    (hOneThirdBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
          let S : MatrixN := CFC.sqrt (dfpReferenceHessian h)
          (‖S⁻¹‖ ^ (2 : ℕ) * h.γ * dfpSigma x xNext h.xStar) ∈ Set.Icc (0 : ℝ) (1 / 3))
    (hcurvBall :
      ∀ x xNext,
        x ∈ Metric.ball h.xStar ρ →
        xNext ∈ Metric.ball h.xStar ρ →
        xNext ≠ x →
        0 < dotProduct (xNext - x) (gradient f xNext - gradient f x))
    (hΓ0 : 0 ≤ Γ0)
    (hGammaDom : h.γ ≤ Γ0)
    (hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0)
    {stageCoeff δStage ρInv ξ : ℝ}
    (hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff)
    (hStageCoeff_one : 1 ≤ stageCoeff)
    (hδc_nonneg : 0 ≤ δc)
    (hδStage : δStage = stageCoeff * δc)
    (hInvRadius : 2 * δStage < ρInv)
    (hInvBound :
      ∀ ⦃B : Operator⦄,
        ‖B - fderiv ℝ (gradient f) h.xStar‖ < ρInv →
        ‖B.inverse‖ ≤ ξ)
    (hξ_pos : 0 < ξ)
    (hδStage_le : δStage ≤ 3 / (26 * ξ))
    {x0 : Point} {B0 : Operator}
    (h0dom :
      (x0, B0) ∈
        dfpStoppingReachablePosDefDom_local
          h.xStar
          (fderiv ℝ (gradient f) h.xStar)
          Γ0
          ρ
          δc) :
    ∃ δDom > 0,
      ∃ AJ :
        JacobianQuasiNewtonIteration
          (Metric.ball h.xStar h.ε)
          (gradient f)
          (dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
          (dfpStoppingUpdateFunction f)
          x0
          B0,
        LinearlyConvergesTo AJ.x h.xStar := by
  let DFstar : Operator := fderiv ℝ (gradient f) h.xStar
  let domPos : Set (Point × Operator) :=
    dfpStoppingReachablePosDefDom_local h.xStar DFstar Γ0 ρ δc
  let nextState :
      {p : Point × Operator // p ∈ domPos} →
        {p : Point × Operator // p ∈ domPos} := fun p ↦
          let Bnext : Operator := Classical.choose <|
            dfpStoppingChosenOrbitStep_local
              (h := h)
              (hρ_pos := hρ_pos)
              (hρle := hρle)
              (hOneThirdBall := hOneThirdBall)
              (hcurvBall := hcurvBall)
              (hΓ0 := hΓ0)
              (hGammaDom := hGammaDom)
              (hWeightedGammaDom := hWeightedGammaDom)
              (hTubeCoeff := hTubeCoeff)
              (hStageCoeff_one := hStageCoeff_one)
              (hδc_nonneg := hδc_nonneg)
              (hδStage := hδStage)
              (hInvRadius := hInvRadius)
              (hInvBound := hInvBound)
              (hξ_pos := hξ_pos)
              (hδStage_le := hδStage_le)
              p.2
          let hstep := Classical.choose_spec <|
            dfpStoppingChosenOrbitStep_local
              (h := h)
              (hρ_pos := hρ_pos)
              (hρle := hρle)
              (hOneThirdBall := hOneThirdBall)
              (hcurvBall := hcurvBall)
              (hΓ0 := hΓ0)
              (hGammaDom := hGammaDom)
              (hWeightedGammaDom := hWeightedGammaDom)
              (hTubeCoeff := hTubeCoeff)
              (hStageCoeff_one := hStageCoeff_one)
              (hδc_nonneg := hδc_nonneg)
              (hδStage := hδStage)
              (hInvRadius := hInvRadius)
              (hInvBound := hInvBound)
              (hξ_pos := hξ_pos)
              (hδStage_le := hδStage_le)
              p.2
          ⟨(quasiNewtonNextIterate (gradient f) p.1.1 p.1.2, Bnext), hstep.2.1⟩
  let orbit : ℕ → {p : Point × Operator // p ∈ domPos} :=
    Nat.rec ⟨(x0, B0), h0dom⟩ fun _ p ↦ nextState p
  let x : ℕ → Point := fun k ↦ (orbit k).1.1
  let B : ℕ → Operator := fun k ↦ (orbit k).1.2
  let δDom : ℝ := (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) + 1) * (2 * δc)
  have hLyapSubset :
      domPos ⊆ dfpStoppingLyapunovDom h.xStar DFstar ρ δDom := by
    intro p hp
    have hSmallTube :
        p ∈
          dfpStoppingLyapunovDom
            h.xStar
            DFstar
            ρ
            (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) * (2 * δc)) :=
      dfpStoppingPosDefCoupledDom_subset_lyapunovDom_local
        (h := h)
        (Γ0 := Γ0)
        (ρ := ρ)
        (δc := δc)
        hΓ0
        hp.1
    refine ⟨hSmallTube.1, hSmallTube.2.trans ?_⟩
    dsimp [δDom]
    have hNormSqNonneg : 0 ≤ ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) := by
      positivity
    have hTwoδc_nonneg : 0 ≤ 2 * δc := by
      linarith
    nlinarith
  have hStepMem :
      ∀ k : ℕ,
        B (k + 1) ∈ dfpStoppingUpdateFunction f (x k) (B k) := by
    intro k
    change (nextState (orbit k)).1.2 ∈ dfpStoppingUpdateFunction f (orbit k).1.1 (orbit k).1.2
    exact
      (Classical.choose_spec <|
        dfpStoppingChosenOrbitStep_local
          (h := h)
          (hρ_pos := hρ_pos)
          (hρle := hρle)
          (hOneThirdBall := hOneThirdBall)
          (hcurvBall := hcurvBall)
          (hΓ0 := hΓ0)
          (hGammaDom := hGammaDom)
          (hWeightedGammaDom := hWeightedGammaDom)
          (hTubeCoeff := hTubeCoeff)
          (hStageCoeff_one := hStageCoeff_one)
          (hδc_nonneg := hδc_nonneg)
          (hδStage := hδStage)
          (hInvRadius := hInvRadius)
          (hInvBound := hInvBound)
          (hξ_pos := hξ_pos)
          (hδStage_le := hδStage_le)
          (orbit k).2).1
  have hHalfAll :
      ∀ k : ℕ,
        ‖x (k + 1) - h.xStar‖ ≤
          (1 / 2 : ℝ) * ‖x k - h.xStar‖ := by
    intro k
    change
      ‖quasiNewtonNextIterate (gradient f) (orbit k).1.1 (orbit k).1.2 - h.xStar‖ ≤
        (1 / 2 : ℝ) * ‖(orbit k).1.1 - h.xStar‖
    exact
      (Classical.choose_spec <|
        dfpStoppingChosenOrbitStep_local
          (h := h)
          (hρ_pos := hρ_pos)
          (hρle := hρle)
          (hOneThirdBall := hOneThirdBall)
          (hcurvBall := hcurvBall)
          (hΓ0 := hΓ0)
          (hGammaDom := hGammaDom)
          (hWeightedGammaDom := hWeightedGammaDom)
          (hTubeCoeff := hTubeCoeff)
          (hStageCoeff_one := hStageCoeff_one)
          (hδc_nonneg := hδc_nonneg)
          (hδStage := hδStage)
          (hInvRadius := hInvRadius)
          (hInvBound := hInvBound)
          (hξ_pos := hξ_pos)
          (hδStage_le := hδStage_le)
          (orbit k).2).2.2
  have hDyadic :
      ∀ k : ℕ, ‖x k - h.xStar‖ ≤ ‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ k := by
    intro k
    induction k with
    | zero =>
        simp [x, orbit]
    | succ k hk =>
        calc
          ‖x (k + 1) - h.xStar‖ ≤ (1 / 2 : ℝ) * ‖x k - h.xStar‖ := hHalfAll k
          _ ≤ (1 / 2 : ℝ) * (‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ k) := by
                gcongr
          _ = ‖x0 - h.xStar‖ * (1 / 2 : ℝ) ^ (k + 1) := by
                rw [pow_succ']
                ring
  let AJ :
      JacobianQuasiNewtonIteration
        (Metric.ball h.xStar h.ε)
        (gradient f)
        (dfpStoppingLyapunovDom h.xStar DFstar ρ δDom)
        (dfpStoppingUpdateFunction f)
        x0
        B0 :=
    { x := x
      B := B
      x_zero := rfl
      B_zero := rfl
      iterates_mem := by
        intro k
        exact Metric.ball_subset_ball hρle ((orbit k).2.1.1)
      in_dom := by
        intro k
        exact hLyapSubset (orbit k).2
      matrices_invertible := by
        intro k
        simpa using
          matrixToOperator_isInvertible_of_posDef (H := operatorToMatrix (B k)) (orbit k).2.2
      step_eq := by
        intro k
        change (nextState (orbit k)).1.1 = quasiNewtonNextIterate (gradient f) (orbit k).1.1 (orbit k).1.2
        simp [nextState]
      update_mem := hStepMem }
  have hlinear : LinearlyConvergesTo AJ.x h.xStar := by
    -- The chosen orbit was built so that every stage contracts by one half on the point side.
    exact
      linearlyConvergesTo_of_halfRate
        AJ.x
        h.xStar
        (norm_nonneg _)
        (by simpa [AJ, x] using hDyadic)
  have hδDom_pos : 0 < δDom := by
    dsimp [δDom]
    have hNormSqPlusOnePos : 0 < ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) + 1 := by
      have hNormSqNonneg : 0 ≤ ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) := by
        positivity
      linarith
    have hTwoδcPos : 0 < 2 * δc := by
      linarith
    exact mul_pos hNormSqPlusOnePos hTwoδcPos
  exact ⟨δDom, hδDom_pos, AJ, hlinear⟩

/-- Helper for Theorem 5 4 15: the proof now pivots directly to a stopping-aware positive-definite
Jacobian witness, so the only remaining blocker is the theorem-local weighted successor estimate
needed to run the explicit recursion. -/
private theorem dfpStoppingDirectJacobianWitness_local
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ ρ > 0, ∃ hρle : ρ ≤ h.ε, ∃ δDom > 0,
      ∃ AJ :
          JacobianQuasiNewtonIteration
            (Metric.ball h.xStar h.ε)
            (gradient f)
            (dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
            (dfpStoppingUpdateFunction f)
            x0
            (matrixToOperator B0),
          (∀ x xNext,
            x ∈ Metric.ball h.xStar ρ →
            xNext ∈ Metric.ball h.xStar ρ →
            xNext ≠ x →
            0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) ∧
          LinearlyConvergesTo AJ.x h.xStar := by
  let DFstar : Operator := fderiv ℝ (gradient f) h.xStar
  let weightedGammaCoeff : ℝ :=
    ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ
  let Γ0 : ℝ := max weightedGammaCoeff h.γ
  let hLocal :
      HasQuasiNewtonLocalConvergenceAssumptions (Metric.ball h.xStar h.ε) (gradient f) :=
    dfpGradientLocalConvergenceAssumptions h
  rcases inverseNormBoundNearReferenceJacobian (hF := hLocal) with
    ⟨ρInv, hρInv_pos, ξ, hξ_pos, hInvBound⟩
  let stageCoeff : ℝ := max (‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ)) 1
  have hΓ0 : 0 ≤ Γ0 := by
    -- Route correction: the direct witness now chooses `Γ0` so it dominates both the raw
    -- source coefficient `h.γ` and the weighted secant coefficient `‖S⁻¹‖² * h.γ`.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_iff.mpr (Or.inl (by positivity))
  have hGammaDom : h.γ ≤ Γ0 := by
    -- The point-side coefficient is dominated once and then threaded through every active step.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_right _ _
  have hWeightedGammaDom :
      ‖(CFC.sqrt (dfpReferenceHessian h))⁻¹‖ ^ (2 : ℕ) * h.γ ≤ Γ0 := by
    -- The same witness coefficient also dominates the weighted secant tail used by the exact
    -- frozen-stage closing theorem.
    dsimp [Γ0, weightedGammaCoeff]
    exact le_max_left _ _
  have hTubeCoeff :
      ‖CFC.sqrt (dfpReferenceHessian h)‖ ^ (2 : ℕ) ≤ stageCoeff := by
    -- The witness-layer stage coefficient dominates the weighted-to-ambient transport factor.
    dsimp [stageCoeff]
    exact le_max_left _ _
  have hStageCoeff_one : 1 ≤ stageCoeff := by
    -- The same coefficient is at least `1`, so the stage radius dominates `δc`.
    dsimp [stageCoeff]
    exact le_max_right _ _
  rcases dfpStoppingCommonCurvatureRadius h h_oneThird with
    ⟨ρ, hρ_pos, hρle, hOneThirdBall, hcurvBall⟩
  let δc : ℝ := min (ρ / 2) (min (ρInv / (4 * stageCoeff)) (3 / (26 * ξ * stageCoeff)))
  let δStage : ℝ := stageCoeff * δc
  have hδc_pos : 0 < δc := by
    -- Route correction: shrink the coupled radius so it also fits the inverse-tube and cutoff
    -- margins required by the explicit active-step control theorem.
    dsimp [δc]
    refine lt_min ?_ ?_
    · positivity
    · refine lt_min ?_ ?_
      · exact div_pos hρInv_pos (by positivity)
      · exact div_pos (by positivity) (by positivity)
  have hδc_nonneg : 0 ≤ δc := le_of_lt hδc_pos
  have hδStage : δStage = stageCoeff * δc := rfl
  have hInvRadius : 2 * δStage < ρInv := by
    have hδc_le : δc ≤ ρInv / (4 * stageCoeff) := by
      dsimp [δc]
      exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hstage_nonneg : 0 ≤ stageCoeff := by positivity
    calc
      2 * δStage = 2 * (stageCoeff * δc) := by rw [hδStage]
      _ ≤ 2 * (stageCoeff * (ρInv / (4 * stageCoeff))) := by
            gcongr
      _ = ρInv / 2 := by
            field_simp [show stageCoeff ≠ 0 by positivity]
            ring
      _ < ρInv := by nlinarith
  have hδStage_le : δStage ≤ 3 / (26 * ξ) := by
    have hδc_le : δc ≤ 3 / (26 * ξ * stageCoeff) := by
      dsimp [δc]
      exact le_trans (min_le_right _ _) (min_le_right _ _)
    calc
      δStage = stageCoeff * δc := hδStage
      _ ≤ stageCoeff * (3 / (26 * ξ * stageCoeff)) := by
            gcongr
      _ = 3 / (26 * ξ) := by
            field_simp [show stageCoeff ≠ 0 by positivity]
  rcases
      dfpStoppingInitialPosDefCoupledSeed_local
        (h := h)
        (Γ0 := Γ0)
        (ρ := ρ)
        (δc := δc)
        hΓ0
        hρ_pos
        hδc_pos with
    ⟨ε, hε_pos, δOp, hδOp_pos, hsmallOp⟩
  rcases dfpInitialOperatorError_of_matrixNormSmall h hδOp_pos with
    ⟨δ, hδ_pos, hδ_to_op⟩
  refine ⟨ε, hε_pos, δ, hδ_pos, ?_⟩
  intro x0 B0 _hx0neq hx0 hB0 hB0pos
  have hB0op : ‖matrixToOperator B0 - DFstar‖ < δOp := hδ_to_op hB0
  rcases hsmallOp (x0 := x0) (B0 := matrixToOperator B0) hx0 hB0op with
    ⟨h0coupled, _hB0inv⟩
  have h0dom :
      (x0, matrixToOperator B0) ∈
        dfpStoppingReachablePosDefDom_local h.xStar DFstar Γ0 ρ δc := by
    refine ⟨h0coupled, ?_⟩
    simpa using hB0pos
  rcases
      dfpStoppingExplicitOrbit_of_smallPosDefSeed_local
        (h := h)
        (Γ0 := Γ0)
        (ρ := ρ)
        (δc := δc)
        (hρ_pos := hρ_pos)
        (hρle := hρle)
        (hδc_pos := hδc_pos)
        (hOneThirdBall := hOneThirdBall)
        (hcurvBall := hcurvBall)
        (hΓ0 := hΓ0)
        (hGammaDom := hGammaDom)
        (hWeightedGammaDom := hWeightedGammaDom)
        (hTubeCoeff := hTubeCoeff)
        (hStageCoeff_one := hStageCoeff_one)
        (hδc_nonneg := hδc_nonneg)
        (hδStage := hδStage)
        (hInvRadius := hInvRadius)
        (hInvBound := hInvBound)
        (hξ_pos := hξ_pos)
        (hδStage_le := hδStage_le)
        h0dom with
    ⟨δDom, hδDom_pos, AJ, hlinear⟩
  exact ⟨ρ, hρ_pos, hρle, δDom, hδDom_pos, AJ, hcurvBall, hlinear⟩

/-- Helper for Theorem 5 4 15: the remaining missing ingredient is one local Jacobian-side
small-start witness for the stopping-aware DFP update on a Lyapunov domain whose point
projection lies in a curvature ball. Once that witness is available, the main theorem reduces to
the already proved Jacobian-to-DFP transport lemmas below. -/
theorem dfpStoppingSmallStartJacobianWitness
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ ρ > 0, ∃ hρle : ρ ≤ h.ε, ∃ δDom > 0,
        ∃ AJ :
          JacobianQuasiNewtonIteration
            (Metric.ball h.xStar h.ε)
            (gradient f)
            (dfpStoppingLyapunovDom h.xStar (fderiv ℝ (gradient f) h.xStar) ρ δDom)
            (dfpStoppingUpdateFunction f)
            x0
            (matrixToOperator B0),
          (∀ x xNext,
            x ∈ Metric.ball h.xStar ρ →
            xNext ∈ Metric.ball h.xStar ρ →
            xNext ≠ x →
            0 < dotProduct (xNext - x) (gradient f xNext - gradient f x)) ∧
          LinearlyConvergesTo AJ.x h.xStar := by
  -- The public witness theorem is now a thin wrapper around the direct positive-definite route.
  exact dfpStoppingDirectJacobianWitness_local D f h h_oneThird

/-- Helper for Chapter05 Theorem 5.4.15: on the moving branch `x₀ ≠ x*`, the remaining proof
obligation is to build one linearly convergent stopping-aware DFP witness from the generic
Theorem 5.4.9 Jacobian small-start package. -/
theorem exists_nonstationary_linearlyConvergentDfpIteration_of_small_initial_errors
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      x0 ≠ h.xStar →
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      ∃ A : DFPHessianIteration D f, A.x0 = x0 ∧ A.B0 = B0 ∧ LinearlyConvergesTo A h.xStar := by
  -- Route correction: isolate the missing Jacobian-side small-start witness in one theorem-local
  -- helper, then finish the source theorem entirely by transport to the stopping-aware
  -- Hessian-side DFP owner.
  rcases dfpStoppingSmallStartJacobianWitness D f h h_oneThird with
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

/-- Theorem 5 4 15 (sun_yuan_otm_ch05_theorem_5_4_15_0263, Chapter05 Theorem 5.4.15): under the neighborhood
one-third condition from `(5.4.83)`, sufficiently small initial DFP errors produce the
source-faithful small-start conclusion recorded by the reusable stopping-aware owner
`DFPSmallStartConvergence D f h.xStar x0 B0`; the initial Hessian seed is required to be
positive definite because the source conclusion is formalized through a well-defined
Hessian-side DFP iteration owner. -/
theorem dfpMethod_linearlyConvergesTo_of_small_initial_errors
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ x0 B0,
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      DFPSmallStartConvergence D f h.xStar x0 B0 := by
  rcases
      exists_nonstationary_linearlyConvergentDfpIteration_of_small_initial_errors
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

end Chapter05Theorem5415
