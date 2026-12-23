/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_4_2
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.Matrix.Diagonal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SunYuanOptimizationTheoryMethods.Chapter07.Algorithm_7_3_9
import SunYuanOptimizationTheoryMethods.Chapter07.Theorem_7_3_1

noncomputable section

open Matrix

section

variable {m n : ℕ}

local notation "StepVector" => EuclideanSpace ℝ (Fin n)
local notation "ResidualVector" => EuclideanSpace ℝ (Fin m)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ
local notation "JacobianMatrix" => Matrix (Fin m) (Fin n) ℝ

-- Domain sampling:
-- * primary domain: damped least-squares / Levenberg-Marquardt stacked residual minimization
-- * sampled chapter owners:
--   `moreDampedLeastSquaresMatrix`
--   `moreDampedLeastSquaresOffset`
--   `moreDampedLeastSquaresObjective`
--   `IsMoreDampedLeastSquaresStep`
-- * core/canonical owner here: `IsMoreDampedLeastSquaresStep`
-- * bridge/view layer here: the Exercise 7.5 identity-scaling specialization `d = 1` together
--   with the explicit closed-form step on `EuclideanSpace ℝ (Fin n)` via `Matrix.toEuclideanLin`
-- * primitive data: the Jacobian `J`, residual vector `r`, and damping parameter `μ`
-- * derived API removed here: duplicate local identity-scaling matrix/offset/objective owners

/-- Helper for Chapter07 Exercise 7.5: composing two Euclidean matrix actions agrees with the
matrix product acting once. -/
private theorem toEuclideanLin_mul_apply
    {l m n : ℕ}
    (A : Matrix (Fin l) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    Matrix.toEuclideanLin A (Matrix.toEuclideanLin B v) =
      Matrix.toEuclideanLin (A * B) v := by
  -- Move to coordinates, where this is the standard `mulVec` associativity identity.
  apply WithLp.ofLp_injective
  simp [Matrix.ofLp_toLpLin (p := (2 : ENNReal)) (q := (2 : ENNReal)), Matrix.mulVec_mulVec]

/-- Helper for Chapter07 Exercise 7.5: the textbook inverse formula solves the regularized normal
equation `(JᵀJ + μ I)s = -Jᵀr`. -/
private theorem explicitDampedStep_solvesNormalEquation
    (J : JacobianMatrix) (r : ResidualVector) {μ : ℝ} (hμ : 0 < μ) :
    solvesLevenbergMarquardtNormalEquation J (trustRegionLevenbergMarquardtGradient J r) μ
      (-((Jᵀ * J + μ • (1 : MatrixN))⁻¹).toEuclideanLin
        (trustRegionLevenbergMarquardtGradient J r)) := by
  let A : MatrixN := Jᵀ * J + μ • (1 : MatrixN)
  let g : StepVector := trustRegionLevenbergMarquardtGradient J r
  have hAUnit : IsUnit A := by
    -- Positive damping makes the regularized normal matrix invertible.
    simpa [A] using (regularized_normal_matrix_posDef J hμ).isUnit
  have hAdet : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hAUnit
  have hApply :
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ g) = g := by
    -- Push the inverse action through `A * A⁻¹ = 1` once.
    calc
      Matrix.toEuclideanLin A (Matrix.toEuclideanLin A⁻¹ g)
          = Matrix.toEuclideanLin (A * A⁻¹) g := by
              rw [toEuclideanLin_mul_apply]
      _ = Matrix.toEuclideanLin (1 : MatrixN) g := by
            rw [Matrix.mul_nonsing_inv A hAdet]
      _ = g := by
            simp
  have hMul :
      A.mulVec (Matrix.toEuclideanLin A⁻¹ g) = g := by
    -- Read the Euclidean equality coordinatewise to recover the raw `mulVec` equation.
    ext i
    exact congrArg (fun v : StepVector ↦ v i) hApply
  have hNeg :
      A.mulVec (-Matrix.toEuclideanLin A⁻¹ g) = -g := by
    -- Negating the inverse-action solution gives the textbook normal-equation right-hand side.
    simpa [Matrix.mulVec_neg] using congrArg Neg.neg hMul
  -- Rewrite the explicit step through `A.mulVec (-v) = -A.mulVec v`.
  simpa [A, g, solvesLevenbergMarquardtNormalEquation] using hNeg

/-- Helper for Chapter07 Exercise 7.5: in the identity-scaling specialization `d = 1`, Moré's
stacked objective is the usual residual norm plus the Tikhonov term `μ ‖s‖²`. -/
private theorem identityScaling_moreDampedLeastSquaresObjective_eq_regularizedObjective
    (J : JacobianMatrix) (r : ResidualVector) {μ : ℝ} (hμ : 0 ≤ μ)
    (s : StepVector) :
    moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ s =
      ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) + μ * ‖s‖ ^ (2 : ℕ) := by
  let u :=
    Matrix.toEuclideanLin (moreDampedLeastSquaresMatrix J (1 : Fin n → ℝ) μ) s +
      moreDampedLeastSquaresOffset r
  have hcoord :
      (EuclideanSpace.equiv (Fin m ⊕ Fin n) ℝ) u =
        Sum.elim
          ((EuclideanSpace.equiv (Fin m) ℝ) (Matrix.toEuclideanLin J s + r))
          ((EuclideanSpace.equiv (Fin n) ℝ)
            (Matrix.toEuclideanLin
              (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s)) := by
    -- Split the stacked residual into the residual block and the damping block once.
    ext i
    cases i with
    | inl i =>
        simp [u, moreDampedLeastSquaresMatrix, moreDampedLeastSquaresOffset,
          Matrix.toEuclideanLin_apply]
    | inr i =>
        simp [u, moreDampedLeastSquaresMatrix, moreDampedLeastSquaresOffset,
          Matrix.toEuclideanLin_apply, Matrix.smul_mulVec]
  have hRegNorm :
      ‖Matrix.toEuclideanLin
          (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s‖ ^ (2 : ℕ) =
        μ * ‖Matrix.toEuclideanLin (moreScalingMatrix (1 : Fin n → ℝ)) s‖ ^ (2 : ℕ) := by
    -- Pull `√μ` out of the Euclidean action and then square the resulting norm.
    rw [show Matrix.toEuclideanLin
        (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s =
          Real.sqrt μ • Matrix.toEuclideanLin (moreScalingMatrix (1 : Fin n → ℝ)) s by
            simp [Matrix.toEuclideanLin_apply]]
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), pow_two, pow_two]
    nlinarith [Real.sq_sqrt hμ]
  -- Convert the stacked norm to coordinate sums and then rewrite each block back to Euclidean norms.
  calc
    moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ s = ‖u‖ ^ (2 : ℕ) := by
      rfl
    _ =
        ∑ i : Fin m ⊕ Fin n,
          ((EuclideanSpace.equiv (Fin m ⊕ Fin n) ℝ) u i) ^ (2 : ℕ) := by
          simpa [u, pow_two] using (EuclideanSpace.real_norm_sq_eq u)
    _ =
        (∑ i : Fin m,
          ((EuclideanSpace.equiv (Fin m) ℝ) (Matrix.toEuclideanLin J s + r) i) ^ (2 : ℕ)) +
        ∑ i : Fin n,
          ((EuclideanSpace.equiv (Fin n) ℝ)
            (Matrix.toEuclideanLin
              (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s) i) ^ (2 : ℕ) := by
          rw [hcoord, Fintype.sum_sum_type]
          simp
    _ =
        ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) +
          ‖Matrix.toEuclideanLin
              (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s‖ ^ (2 : ℕ) := by
          simpa [pow_two] using
            congrArg₂ (· + ·)
              (EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin J s + r)).symm
              (EuclideanSpace.real_norm_sq_eq
                (Matrix.toEuclideanLin
                  (Real.sqrt μ • moreScalingMatrix (1 : Fin n → ℝ)) s)).symm
    _ =
        ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) +
          μ * ‖Matrix.toEuclideanLin (moreScalingMatrix (1 : Fin n → ℝ)) s‖ ^ (2 : ℕ) := by
          rw [hRegNorm]
    _ = ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) + μ * ‖s‖ ^ (2 : ℕ) := by
          simp [moreScalingMatrix]

/-- Helper for Chapter07 Exercise 7.5: after multiplying by `1 / 2`, the identity-scaled stacked
objective becomes the regularized quadratic form from Theorem 7.3.1. -/
private theorem halfResidualNorm_eq_leastSquaresQuadratic
    (J : JacobianMatrix) (r : ResidualVector) (s : StepVector) :
    ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) =
      ((1 : ℝ) / 2) * ‖r‖ ^ (2 : ℕ) +
        dotProduct (trustRegionLevenbergMarquardtGradient J r) s +
        ((1 : ℝ) / 2) * dotProduct s ((Jᵀ * J).mulVec s) := by
  have hcross :
      dotProduct (trustRegionLevenbergMarquardtGradient J r) s =
        dotProduct (Matrix.toEuclideanLin J s) r := by
    -- Convert the transpose action to the residual-side dot product once.
    calc
      dotProduct (trustRegionLevenbergMarquardtGradient J r) s
          = dotProduct s (trustRegionLevenbergMarquardtGradient J r) := by
              rw [dotProduct_comm]
      _ = Matrix.vecMul s.ofLp Jᵀ ⬝ᵥ r.ofLp := by
            rw [trustRegionLevenbergMarquardtGradient, Matrix.toEuclideanLin_apply,
              Matrix.dotProduct_mulVec]
      _ = dotProduct (J.mulVec s.ofLp) r.ofLp := by
            simpa using (congrArg (fun v : Fin m → ℝ ↦ dotProduct v r.ofLp)
              (Matrix.vecMul_transpose J s.ofLp))
      _ = dotProduct (Matrix.toEuclideanLin J s) r := by
            rw [Matrix.toEuclideanLin_apply]
  have hquad :
      dotProduct s ((Jᵀ * J).mulVec s) = ‖Matrix.toEuclideanLin J s‖ ^ (2 : ℕ) := by
    -- Collapse the Gram quadratic term to the squared norm of `J s`.
    calc
      dotProduct s ((Jᵀ * J).mulVec s)
          = dotProduct s (Jᵀ.mulVec (J.mulVec s.ofLp)) := by
              rw [Matrix.mulVec_mulVec]
      _ = dotProduct (J.mulVec s.ofLp) (J.mulVec s.ofLp) := by
            rw [Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = ‖Matrix.toEuclideanLin J s‖ ^ (2 : ℕ) := by
            simpa [pow_two, dotProduct, Matrix.toEuclideanLin_apply] using
              (EuclideanSpace.real_norm_sq_eq (Matrix.toEuclideanLin J s)).symm
  -- Expand the residual norm once, then rewrite the cross and quadratic terms.
  rw [norm_add_sq_real, hquad]
  have hcross' :
      inner ℝ (Matrix.toEuclideanLin J s) r =
        dotProduct (trustRegionLevenbergMarquardtGradient J r) s := by
    simpa [PiLp.inner_apply, dotProduct, mul_comm] using hcross.symm
  rw [hcross']
  ring

/-- Helper for Chapter07 Exercise 7.5: after multiplying by `1 / 2`, the identity-scaled stacked
objective becomes the regularized quadratic form from Theorem 7.3.1. -/
private theorem halfIdentityScalingObjective_eq_regularizedQuadratic
    (J : JacobianMatrix) (r : ResidualVector) {μ : ℝ} (hμ : 0 ≤ μ)
    (s : StepVector) :
    ((1 : ℝ) / 2) * moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ s =
      ((1 : ℝ) / 2) * ‖r‖ ^ (2 : ℕ) +
        dotProduct (trustRegionLevenbergMarquardtGradient J r) s +
        ((1 : ℝ) / 2) * dotProduct s ((Jᵀ * J + μ • (1 : MatrixN)).mulVec s) := by
  have hμTerm :
      ((1 : ℝ) / 2) * (μ * ‖s‖ ^ (2 : ℕ)) =
        ((1 : ℝ) / 2) * dotProduct s ((μ • (1 : MatrixN)).mulVec s) := by
    -- Rewrite the regularization term as the identity-matrix quadratic form.
    have hone :
        dotProduct s ((1 : MatrixN).mulVec s) = ‖s‖ ^ (2 : ℕ) := by
      simpa [Matrix.one_mulVec, dotProduct, pow_two] using
        (EuclideanSpace.real_norm_sq_eq s).symm
    rw [← hone]
    simp [Matrix.smul_mulVec, dotProduct_smul, mul_assoc, mul_left_comm, mul_comm]
  -- Normalize the stacked objective, then fold the extra quadratic term into `JᵀJ + μ I`.
  calc
    ((1 : ℝ) / 2) * moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ s
        = ((1 : ℝ) / 2) *
            (‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) + μ * ‖s‖ ^ (2 : ℕ)) := by
              rw [identityScaling_moreDampedLeastSquaresObjective_eq_regularizedObjective
                J r hμ s]
    _ = ((1 : ℝ) / 2) * ‖Matrix.toEuclideanLin J s + r‖ ^ (2 : ℕ) +
          ((1 : ℝ) / 2) * (μ * ‖s‖ ^ (2 : ℕ)) := by
          ring
    _ = (((1 : ℝ) / 2) * ‖r‖ ^ (2 : ℕ) +
          dotProduct (trustRegionLevenbergMarquardtGradient J r) s +
          ((1 : ℝ) / 2) * dotProduct s ((Jᵀ * J).mulVec s)) +
          ((1 : ℝ) / 2) * dotProduct s ((μ • (1 : MatrixN)).mulVec s) := by
          rw [halfResidualNorm_eq_leastSquaresQuadratic J r s, hμTerm]
    _ = ((1 : ℝ) / 2) * ‖r‖ ^ (2 : ℕ) +
          dotProduct (trustRegionLevenbergMarquardtGradient J r) s +
          ((1 : ℝ) / 2) * dotProduct s ((Jᵀ * J + μ • (1 : MatrixN)).mulVec s) := by
          simp [Matrix.add_mulVec, dotProduct_add]
          ring

/-- Chapter07 Exercise 7.5: for `r : ResidualVector`, `J : JacobianMatrix`, and `μ > 0`, the
explicit damped least-squares solution minimizes Moré's stacked damped least-squares objective in
the identity-scaling specialization `d = 1`. In the source notation this is the minimizer of
`s ↦ ‖W s + y‖²`, where `W = [J; √μ I]` and `y = [r; 0]`. -/
theorem dampedLeastSquaresStep_isMoreDampedLeastSquaresStep
    (J : JacobianMatrix) (r : ResidualVector) (μ : ℝ) (hμ : 0 < μ) :
    IsMoreDampedLeastSquaresStep J r (1 : Fin n → ℝ) μ
      (-((Jᵀ * J + μ • (1 : MatrixN))⁻¹).toEuclideanLin
        (trustRegionLevenbergMarquardtGradient J r)) := by
  let step : StepVector :=
    -((Jᵀ * J + μ • (1 : MatrixN))⁻¹).toEuclideanLin
      (trustRegionLevenbergMarquardtGradient J r)
  have hstep :
      solvesLevenbergMarquardtNormalEquation J (trustRegionLevenbergMarquardtGradient J r) μ
        step := by
    -- The explicit inverse formula is exactly the regularized normal-equation solution.
    simpa [step] using explicitDampedStep_solvesNormalEquation J r hμ
  rw [IsMoreDampedLeastSquaresStep, isMinOn_iff]
  intro x _
  by_cases hxs : x = step
  · -- The minimizer comparison is tautological at the chosen step itself.
    subst x
    simp [step]
  · have hHalfStrict :
        ((1 : ℝ) / 2) * moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ step <
          ((1 : ℝ) / 2) * moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ x := by
      -- Route correction: compare the two steps through the regularized quadratic model,
      -- where strict minimality is already available.
      have hQuadStrict :
          ((1 : ℝ) / 2) * dotProduct step ((Jᵀ * J + μ • (1 : MatrixN)).mulVec step) +
              dotProduct (trustRegionLevenbergMarquardtGradient J r) step <
            ((1 : ℝ) / 2) * dotProduct x ((Jᵀ * J + μ • (1 : MatrixN)).mulVec x) +
              dotProduct (trustRegionLevenbergMarquardtGradient J r) x := by
        simpa [step, add_comm, add_left_comm, add_assoc, mul_comm, mul_left_comm, mul_assoc,
          div_eq_mul_inv] using
          regularized_quadratic_strict_min
            J
            (trustRegionLevenbergMarquardtGradient J r)
            step
            x
            hμ
            hstep
            hxs
      rw [halfIdentityScalingObjective_eq_regularizedQuadratic J r (le_of_lt hμ) step,
        halfIdentityScalingObjective_eq_regularizedQuadratic J r (le_of_lt hμ) x]
      linarith
    have hObjectiveLe :
        moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ step ≤
          moreDampedLeastSquaresObjective J r (1 : Fin n → ℝ) μ x := by
      nlinarith
    simpa [step] using hObjectiveLe

end
