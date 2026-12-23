/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Assumption_5_4_2
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

section Chapter05Lemma5419

variable {n : ℕ}

private abbrev Point (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev MatrixN (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

open scoped Matrix.Norms.Frobenius
open scoped Matrix.Norms.L2Operator
open scoped MatrixOrder

-- This foundation module keeps the Frobenius-based DFP owner layer required by
-- Chapter05 Lemma 5.4.19 while exposing the reusable Hessian-run bridge API to
-- downstream Chapter 5 files.

/-- The Hessian-side DFP update
`B + (sᵀ y)⁻¹ • y yᵀ - (sᵀ B s)⁻¹ • (B s) (B s)ᵀ`, reusing the canonical Chapter 5
Hessian-update owner `bfgsHessianUpdate`. -/
abbrev frobeniusDfpHessianUpdate
    (B : MatrixN n) (s y : Point n) : MatrixN n :=
  bfgsHessianUpdate B s y

/-- The DFP Hessian-side update name is a source-facing bridge to the canonical Chapter 5
owner `bfgsHessianUpdate`. -/
@[simp] theorem dfpHessianUpdate_eq_bfgsHessianUpdate
    (B : MatrixN n) (s y : Point n) :
    frobeniusDfpHessianUpdate B s y = bfgsHessianUpdate B s y :=
  rfl

/-- The reference Hessian `∇²f(x*)` used in the local DFP estimates. -/
def frobeniusDfpReferenceHessian
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : MatrixN n :=
  quasiNewtonHessianMatrix f h.xStar

/-- The explicit Frobenius norm on `MatrixN`, used when the file also needs the `ℓ²` operator
norm for matrix-vector transport estimates. -/
def frobeniusDfpFrobeniusNorm (M : MatrixN n) : ℝ :=
  matrixFrobeniusNorm M

/-- The inverse-weighted Frobenius-type DFP matrix norm
`‖E‖_{DFP,A} = ‖A⁻¹ * E * A⁻¹‖` used in Chapter05 Theorem 5.4.15. -/
def frobeniusDfpMatrixNorm (A E : MatrixN n) : ℝ :=
  frobeniusDfpFrobeniusNorm (((A⁻¹) * E * (A⁻¹)) : MatrixN n)

/-- The square-root-weighted Frobenius-type DFP matrix norm
`‖E‖_{DFP,sqrt,A} = ‖A^{-1 / 2} * E * A^{-1 / 2}‖` used in the `(5.4.123)` estimate. -/
def frobeniusDfpSqrtWeightedMatrixNorm (A E : MatrixN n) : ℝ :=
  frobeniusDfpFrobeniusNorm ((((CFC.sqrt A)⁻¹) * E * ((CFC.sqrt A)⁻¹)) : MatrixN n)

/-- The local error size `σ(x, xNext) = max {‖x - x*‖, ‖xNext - x*‖}`. -/
def frobeniusDfpSigma (x xNext xStar : Point n) : ℝ :=
  max ‖x - xStar‖ ‖xNext - xStar‖

/-- The neighborhood form of `(5.4.83)` from Chapter05 Theorem 5.4.15: with
`μ = ‖(frobeniusDfpReferenceHessian h)⁻¹‖`, one has
`μ * h.γ * frobeniusDfpSigma x xNext h.xStar ≤ 1 / 3` for all `x`, `xNext` in some ball about
`h.xStar`. -/
def frobeniusDfpOneThirdConditionInNeighborhood
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : Prop :=
  ∃ ρ > 0, ∀ x xNext,
    x ∈ Metric.ball h.xStar ρ →
    xNext ∈ Metric.ball h.xStar ρ →
      ‖(frobeniusDfpReferenceHessian h)⁻¹‖ * h.γ * frobeniusDfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ)

namespace DFPFrobenius

/-- The exact-ball form of `(5.4.83)` on the distinguished ball `Metric.ball h.xStar h.ε`:
`‖(frobeniusDfpReferenceHessian h)⁻¹‖ * h.γ * frobeniusDfpSigma x xNext h.xStar ≤ 1 / 3`. -/
def dfpOneThirdConditionOnBall
    {D : Set (Point n)} {f : Point n → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f) : Prop :=
  ∀ x xNext,
    x ∈ Metric.ball h.xStar h.ε →
    xNext ∈ Metric.ball h.xStar h.ε →
      ‖(frobeniusDfpReferenceHessian h)⁻¹‖ * h.γ * frobeniusDfpSigma x xNext h.xStar ≤ (1 / 3 : ℝ)

/-- The exact-ball one-third condition implies the Chapter05 Theorem 5.4.15 neighborhood
one-third condition. -/
theorem dfpOneThirdConditionInNeighborhood_of_onBall
    {D : Set (Point n)} {f : Point n → ℝ}
    {h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f}
    (h_ball : dfpOneThirdConditionOnBall h) :
    frobeniusDfpOneThirdConditionInNeighborhood h := by
  refine ⟨h.ε, h.ε_pos, ?_⟩
  intro x xNext hx hxNext
  exact h_ball x xNext hx hxNext

/-- The normalized DFP angle `θ` from `(5.4.125)`, namely
`‖A^{-1 / 2} * (B - A) * s‖ / (‖B - A‖_{DFP,A} * ‖A^{1 / 2} * s‖)`, with value `0` when the
denominator vanishes. -/
def dfpErrorAngle (A B : MatrixN n) (s : Point n) : ℝ :=
  let weightedStep := Matrix.toEuclideanLin (CFC.sqrt A) s
  let denom := frobeniusDfpSqrtWeightedMatrixNorm A (B - A) * ‖weightedStep‖
  if denom = 0 then 0
  else
    ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN n))
        weightedStep‖ /
      denom

/-- Away from the guarded zero denominator, `dfpErrorAngle` is exactly the weighted normalized
defect ratio used in Lemma 5.4.17. -/
theorem dfpErrorAngle_eq_weightedRatio_of_den_ne_local
    (A B : MatrixN n) (s : Point n)
    (hden :
      frobeniusDfpSqrtWeightedMatrixNorm A (B - A) *
          ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖ ≠
        0) :
    dfpErrorAngle A B s =
      ‖Matrix.toEuclideanLin ((((CFC.sqrt A)⁻¹) * (B - A) * ((CFC.sqrt A)⁻¹) : MatrixN n))
          (Matrix.toEuclideanLin (CFC.sqrt A) s)‖ /
        (frobeniusDfpSqrtWeightedMatrixNorm A (B - A) * ‖Matrix.toEuclideanLin (CFC.sqrt A) s‖) := by
  simp [dfpErrorAngle, hden]

/-- Euclidean matrix actions compose by matrix multiplication. -/
theorem toEuclideanLin_mul_apply
    (A B : MatrixN n)
    (z : Point n) :
    Matrix.toEuclideanLin (A * B) z =
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin B z) := by
  apply WithLp.ofLp_injective
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, Matrix.mulVec_mulVec]

/-- A Hessian-side DFP run on `D` for `f` consists of iterates `x k`, Hessian approximations
`B k`, and explicit gradients `g k`, with every iterate in `D`, positive definite Hessian
approximations, the full DFP step relation `x (k + 1) = x k - B k⁻¹ g k`, and the DFP
Hessian update at every stage. The canonical Chapter 5 owner remains
`GeneralQuasiNewtonMethod`; this structure is the source-facing Hessian-side matrix bridge. -/
structure DFPHessianRun
    (D : Set (Point n)) (f : Point n → ℝ) where
  B0 : MatrixN n
  x : ℕ → Point n
  B : ℕ → MatrixN n
  g : ℕ → Point n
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
        frobeniusDfpHessianUpdate (B k) (x (k + 1) - x k) (g (k + 1) - g k)

attribute [simp] DFPHessianRun.B_zero

/-- A Hessian-side DFP run can be used as its iterate sequence `x`. -/
instance instCoeFunDFPHessianRun
    {D : Set (Point n)} {f : Point n → ℝ} :
    CoeFun (DFPHessianRun D f) (fun _ ↦ ℕ → Point n) where
  coe A := A.x

namespace DFPHessianRun

/-- Evaluating a Hessian-side DFP run as a function returns its iterate sequence. -/
@[simp] theorem coe_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The initial iterate of a Hessian-side DFP run. -/
abbrev x0
    {D : Set (Point n)} {f : Point n → ℝ} (A : DFPHessianRun D f) : Point n :=
  A 0

/-- The secant-curvature condition forces every DFP step to be nonzero. -/
theorem step_ne_zero
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.x (k + 1) - A.x k ≠ 0 := by
  intro hstep_zero
  have hcurvature_ne :
      dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ≠ 0 :=
    ne_of_gt (A.secant_curvature_pos k)
  exact hcurvature_ne (by simp [hstep_zero])

/-- Positive-definite Hessian approximations make the DFP step quadratic form positive. -/
theorem step_quadratic_pos
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    0 < dotProduct
      (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) := by
  have hstep_ne : (A.x (k + 1)).ofLp - (A.x k).ofLp ≠ 0 := by
    intro hstep_zero
    apply A.step_ne_zero k
    simpa using congrArg (WithLp.toLp 2) hstep_zero
  change 0 <
    dotProduct
      ((A.x (k + 1)).ofLp - (A.x k).ofLp)
      ((A.B k).mulVec ((A.x (k + 1)).ofLp - (A.x k).ofLp))
  exact (A.matrices_posDef k).dotProduct_mulVec_pos hstep_ne

/-- Every DFP stage carries the iterate, gradient, positivity, step, curvature, quadratic, and
update data recorded in `DFPHessianRun D f`. -/
theorem stepSpec
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.x k ∈ D ∧
      HasGradientAt f (A.g k) (A.x k) ∧
      (A.B k).PosDef ∧
      A.x (k + 1) = A.x k - Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) ∧
      0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ∧
      0 < dotProduct
        (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) ∧
      A.B (k + 1) =
        frobeniusDfpHessianUpdate (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) := by
  exact ⟨A.iterates_mem k, A.hasGradientAt k, A.matrices_posDef k, A.step_eq k,
    A.secant_curvature_pos k, A.step_quadratic_pos k, A.dfp_update k⟩

/-- The next Hessian approximation in a DFP Hessian run satisfies the Hessian-form
quasi-Newton equation on the realized secant pair. -/
theorem hessian_quasiNewtonEquation
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    satisfiesQuasiNewtonEquationHessianForm
      (Matrix.toEuclideanLin (A.B (k + 1)))
      (A.x (k + 1) - A.x k)
      (A.g (k + 1) - A.g k) := by
  let s : Point n := A.x (k + 1) - A.x k
  let y : Point n := A.g (k + 1) - A.g k
  have hsy : dotProduct s y ≠ 0 := ne_of_gt (A.secant_curvature_pos k)
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
    simpa [s] using A.step_quadratic_pos k
  refine satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mpr ?_
  rw [A.dfp_update k]
  simpa [s, y, Matrix.mulVec_sub] using
    congrArg WithLp.ofLp
      (bfgsHessianUpdate_mulVec (A.B k) s y (by simpa [dotProduct_comm] using hsy)
        (ne_of_gt hsBs_pos))

/-- Positive definiteness of the next Hessian approximation turns the Hessian-form secant
equation into the inverse-form one used by `GeneralQuasiNewtonMethod`. -/
theorem quasiNewtonEquation_of_posDef
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    satisfiesQuasiNewtonEquation
      (Matrix.toEuclideanLin ((A.B (k + 1))⁻¹))
      (A.g (k + 1) - A.g k)
      (A.x (k + 1) - A.x k) := by
  let _ := (A.matrices_posDef (k + 1)).isUnit.invertible
  have hMul :
      Matrix.toEuclideanLin ((A.B (k + 1))⁻¹) *
          Matrix.toEuclideanLin (A.B (k + 1)) =
        1 := by
    ext x i
    simp [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  exact satisfiesQuasiNewtonEquation_of_mul_eq_one hMul (A.hessian_quasiNewtonEquation k)

/-- The canonical inverse-form quasi-Newton view of a Hessian-side DFP run. The iterate and
gradient data are unchanged, the inverse operator is `Matrix.toEuclideanLin ((A.B k)⁻¹)`, and
the full DFP step is recorded as unit step size in `GeneralQuasiNewtonMethod`. -/
abbrev toGeneralQuasiNewtonMethod
    {D : Set (Point n)} {f : Point n → ℝ} (A : DFPHessianRun D f) :
    GeneralQuasiNewtonMethod f :=
  { ε := 0
    x := A.x
    H := fun k ↦ Matrix.toEuclideanLin ((A.B k)⁻¹)
    g := A.g
    d := fun k ↦ -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)
    α := fun _ ↦ 1
    epsilon_nonneg := le_rfl
    hasGradientAt := A.hasGradientAt
    direction_eq := fun k _ ↦ rfl
    stepSize_pos := fun _ _ ↦ zero_lt_one
    update := fun k _ ↦ by
      change A.x (k + 1) = A.x k + (1 : ℝ) • (-Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k))
      simpa [sub_eq_add_neg] using A.step_eq k
    stationaryContinuation := fun k hk ↦ by
      have hg_norm : ‖A.g k‖ = 0 := le_antisymm hk (norm_nonneg _)
      have hg : A.g k = 0 := norm_eq_zero.mp hg_norm
      simpa [hg] using A.step_eq k
    quasiNewtonEquation := fun _ _ ↦ by
      simpa using A.quasiNewtonEquation_of_posDef _ }

@[simp] theorem toGeneralQuasiNewtonMethod_coe_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod k = A k :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_g
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.g k = A.g k :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_d
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_α
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.α k = 1 :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_matrix
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.matrix k = (A.B k)⁻¹ := by
  simp [GeneralQuasiNewtonMethod.matrix]

@[simp] theorem toGeneralQuasiNewtonMethod_x0
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) :
    A.toGeneralQuasiNewtonMethod.x0 = A.x0 :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_matrix0
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : DFPHessianRun D f) :
    A.toGeneralQuasiNewtonMethod.matrix0 = (A.B0)⁻¹ := by
  simp [GeneralQuasiNewtonMethod.matrix0]

end DFPHessianRun

/-- Applying the inverse square-root weight to the weighted DFP step recovers the original
realized step. -/
theorem sqrtWeightedStep_recover_local
    {D : Set (Point n)}
    {f : Point n → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let S : MatrixN n := CFC.sqrt (frobeniusDfpReferenceHessian h)
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k)) =
      A.x (k + 1) - A.x k := by
  dsimp
  set Gstar : MatrixN n := frobeniusDfpReferenceHessian h
  set S : MatrixN n := CFC.sqrt Gstar
  have hGstarPos : Gstar.PosDef := by
    simpa [Gstar, frobeniusDfpReferenceHessian] using h.xStar_hessian_posDef
  have hSunit : IsUnit S := by
    simpa [S] using
      (CFC.isUnit_sqrt_iff Gstar hGstarPos.posSemidef.nonneg).2 hGstarPos.isUnit
  have hSdet : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp hSunit
  calc
    Matrix.toEuclideanLin S⁻¹ (Matrix.toEuclideanLin S (A.x (k + 1) - A.x k))
        = Matrix.toEuclideanLin (S⁻¹ * S) (A.x (k + 1) - A.x k) := by
            rw [toEuclideanLin_mul_apply]
    _ = A.x (k + 1) - A.x k := by
          rw [Matrix.nonsing_inv_mul S hSdet]
          simp

/-- Helper for Chapter05 Lemma 5.4.19: when the Hessian Lipschitz constant is zero, the local
stage coefficient `βk` from the weighted contraction surface vanishes identically. -/
theorem weightedStageBeta_eq_zero_of_gamma_zero_local
    {D : Set (Point n)}
    {f : Point n → ℝ}
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (hγ : (h.γ : ℝ) = 0)
    (A : DFPHessianRun D f)
    (k : ℕ) :
    let Gstar : MatrixN n := frobeniusDfpReferenceHessian h
    let S : MatrixN n := CFC.sqrt Gstar
    let βk : ℝ := ‖S⁻¹‖ ^ (2 : ℕ) * h.γ * frobeniusDfpSigma (A.x k) (A.x (k + 1)) h.xStar
    βk = 0 := by
  -- Rewrite the frozen-stage coefficient once and collapse the vanished Lipschitz factor.
  dsimp
  rw [hγ]
  ring

-- Route correction: the witness-producing contraction theorem is assembled in
-- `Lemma_5_4_19.lean`, where the later local-contraction API is available without forcing this
-- foundation file to depend on downstream helper modules.

end DFPFrobenius

end Chapter05Lemma5419
