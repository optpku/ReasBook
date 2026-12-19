/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_4
import SunYuanOptimizationTheoryMethods.Chapter06.Algorithm_6_2_2
import ReasLib.Optimization.BFGS.InverseUpdate.Residual
import ReasLib.Optimization.BFGS.InverseUpdate.Transport

noncomputable section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

/-! # Exercise 6.14. Collinear scaling of the inverse BFGS update -/

/-- Chapter06 Exercise 6.14 (1): the compact collinear scaling BFGS formula writes
`collinearScalingBFGSMatrixUpdate γ C s y` as `γ^2` times the Chapter 5 inverse-BFGS update. -/
theorem collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate
    (γ : ℝ) (C : MatrixN) (s y : Point) :
    collinearScalingBFGSMatrixUpdate γ C s y = γ ^ 2 • bfgsInverseUpdate C s y := by
  simp [collinearScalingBFGSMatrixUpdate, bfgsInverseUpdate]

/-- Chapter06 Exercise 6.14 (2): the expanded collinear scaling BFGS formula is obtained by
scaling the expanded inverse-BFGS identity by `γ^2`. -/
theorem collinearScalingBFGSMatrixUpdate_eq_scaledExpandedForm
    (γ : ℝ) (C : MatrixN) (s y : Point) :
    collinearScalingBFGSMatrixUpdate γ C s y =
      γ ^ 2 •
        (C +
          ((1 + dotProduct y (C.mulVec y) / dotProduct s y) * (dotProduct s y)⁻¹) •
            Matrix.vecMulVec s s -
          (dotProduct s y)⁻¹ •
            (Matrix.vecMulVec s y * C + C * Matrix.vecMulVec y s)) := by
  rw [collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate]
  simpa [Matrix.toEuclideanLin] using
    congrArg (fun M : MatrixN ↦ γ ^ 2 • M) (bfgsInverseUpdate_eq_expandedForm C s y)

/-- Chapter06 Exercise 6.14 (3): the residual collinear scaling BFGS formula is obtained by
scaling the residual inverse-BFGS identity by `γ^2`. -/
theorem collinearScalingBFGSMatrixUpdate_eq_scaledResidualForm
    (γ : ℝ) (C : MatrixN) (s y : Point) (hC : C.IsSymm) :
    collinearScalingBFGSMatrixUpdate γ C s y =
      let r := s - C.mulVec y
      γ ^ 2 •
        (C + (dotProduct s y)⁻¹ • (Matrix.vecMulVec r s + Matrix.vecMulVec s r) -
          (dotProduct r y * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) •
            Matrix.vecMulVec s s) := by
  rw [collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate]
  simpa [Matrix.toEuclideanLin] using
    congrArg (fun M : MatrixN ↦ γ ^ 2 • M) (bfgsInverseUpdate_eq_residualForm C s y hC)

open Matrix

/-- The two-residual expansion works for a nonsymmetric matrix as well.
The row residual is formed with the transpose action. -/
theorem collinearScalingBFGSMatrixUpdate_eq_scaledTwoResidualForm
    (γ : ℝ) (C : MatrixN) (s y : Point) :
    collinearScalingBFGSMatrixUpdate γ C s y =
      let r := s - C.mulVec y
      let q := s.ofLp - Matrix.vecMul y C
      γ ^ 2 •
        (C + (dotProduct s y)⁻¹ • (vecMulVec r s + vecMulVec s q) -
          (dotProduct r y * (dotProduct s y)⁻¹ * (dotProduct s y)⁻¹) • vecMulVec s s) := by
  rw [collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate,
    bfgsInverseUpdate_eq_inverseUpdate, BFGS.inverseUpdate_eq_twoResidualForm]
  rfl

/-- The transformed secant equation obtained directly from (6.2.86). -/
theorem collinearScalingBFGSMatrixUpdate_secant (γ : ℝ) (C : MatrixN) (s y : Point)
    (hsy : dotProduct s y ≠ 0) :
    (collinearScalingBFGSMatrixUpdate γ C s y).toEuclideanLin y = γ ^ 2 • s := by
  rw [collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate]
  simpa using congrArg (fun z => γ ^ 2 • z) (bfgsInverseUpdate_mulVec C s y hsy)

/-- Formula (6.2.84) for the gradient difference in the new coordinates.
The row-vector equation for `r` is (6.2.45). -/
theorem collinearScaling_gradientDifference
    (J : MatrixN) (h : Fin n → ℝ) (γ : ℝ) (s g g' : Point)
    (hγ : γ ≠ 0) (hgs : dotProduct g s ≠ 0) :
    let U := J - vecMulVec s h
    let J' := γ • U
    let h' := ((1 - γ) / (γ * dotProduct g s)) • (g ᵥ* J')
    let y := γ • g' - γ⁻¹ • g
    y ᵥ* U = g' ᵥ* J' - γ⁻¹ • (g ᵥ* (J' + vecMulVec s h')) := by
  dsimp only
  rw [WithLp.ofLp_sub, WithLp.ofLp_smul, WithLp.ofLp_smul, sub_vecMul, smul_vecMul,
    smul_vecMul, vecMul_add, vecMul_vecMulVec, vecMul_smul, vecMul_smul]
  simp only [smul_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  field_simp
  ring

/-- Exercise 6.14. Start with the symmetric inverse update (6.2.82) in
the scaled coordinates. After substituting (6.2.80), (6.2.81), (6.2.45)
and the step relation (6.2.46), the congruence (6.2.83) gives (6.2.86).
No invertibility of the coordinate matrix is used. -/
theorem collinearScalingBFGSMatrixUpdate_from_scaled_coordinates
    (J H : MatrixN) (h : Fin n → ℝ) (γ : ℝ) (v s g g' : Point)
    (hH : H.IsSymm) (hγ : γ ≠ 0) (hgs : dotProduct g s ≠ 0)
    (hv : (γ • (J - vecMulVec s h)) *ᵥ v = γ • s.ofLp)
    (hsy : dotProduct s (γ • g' - γ⁻¹ • g).ofLp ≠ 0) :
    let J' := γ • (J - vecMulVec s h)
    let h' := ((1 - γ) / (γ * dotProduct g s)) • (g ᵥ* J')
    let r : Point := WithLp.toLp 2 (g' ᵥ* J' - γ⁻¹ • (g ᵥ* (J' + vecMulVec s h')))
    let z := v - H.toEuclideanLin r
    let H' := H + (dotProduct v r)⁻¹ • (vecMulVec z v + vecMulVec v z) -
      (dotProduct z r * (dotProduct v r)⁻¹ * (dotProduct v r)⁻¹) • vecMulVec v v
    J' * H' * J'ᵀ =
      collinearScalingBFGSMatrixUpdate γ (J * H * Jᵀ) s (γ • g' - γ⁻¹ • g) := by
  intro J' h' r z H'
  have hU : (J - vecMulVec s h) *ᵥ v = s.ofLp := by
    rw [smul_mulVec] at hv
    simpa only [inv_smul_smul₀ hγ] using congrArg (fun f : Fin n → ℝ => γ⁻¹ • f) hv
  have hr : (γ • g' - γ⁻¹ • g).ofLp ᵥ* (J - vecMulVec s h) = r.ofLp :=
    collinearScaling_gradientDifference J h γ s g g' hγ hgs
  have hH' : H' = BFGS.inverseUpdate H r v :=
    (BFGS.inverseUpdate_eq_residualForm H v r hH).symm
  rw [hH', collinearScalingBFGSMatrixUpdate_eq_scaledBfgsInverseUpdate,
    bfgsInverseUpdate_eq_inverseUpdate]
  exact BFGS.inverseUpdate_collinearScaling H J h γ v r s (γ • g' - γ⁻¹ • g) hU hr hsy
