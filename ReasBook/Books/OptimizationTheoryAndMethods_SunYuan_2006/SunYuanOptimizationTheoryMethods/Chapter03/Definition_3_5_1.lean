/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Data.Real.Sign
import Mathlib.LinearAlgebra.Eigenspace.Basic
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_4_3
import ReasLib.Analysis.Calculus.Gradient.Hessian.Curvature
import ReasLib.Optimization.LineSearch.DescentPair
import ReasLib.Optimization.LineSearch.DescentDirection

noncomputable section

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

-- Mathlib recall: use `gradient` and `fderiv` for the Hessian owner,
-- and `Module.End.HasEigenvalue` for the negative-eigenvalue condition.

#check @_root_.hessianAt

#check @_root_.hessianQuadraticAt

#check @_root_.IsIndefinitePoint

#check @_root_.IsIndefinitePoint.gradient_differentiableAt

#check @_root_.isIndefinitePoint_iff

#check @_root_.IsNegativeCurvatureDirectionAt

#check @_root_.isNegativeCurvatureDirectionAt_iff

#check @_root_.IsNegativeCurvatureDirectionAt.isIndefinitePoint

#check @_root_.IsIndefiniteDescentPairAt

#check @_root_.IsIndefiniteDescentPairAt.hessianQuadratic_neg

#check @_root_.IsNonIndefiniteDescentPairAt

#check @_root_.IsNonIndefiniteDescentPairAt.inner_left_neg

#check @_root_.hessianQuadraticAt_eq_mul_normSq_of_eigenvector

#check @_root_.isNegativeCurvatureDirectionAt_of_negative_eigenvector

#check @_root_.isIndefinitePoint_of_hasNegativeEigenvalue

#check @_root_.HasPositiveSemidefiniteHessianAt

#check @_root_.IsDescentPairAt

#check @_root_.IsDescentPairAt.inner_left_nonpos

#check @_root_.IsDescentPairAt.hessianQuadratic_nonpos

#check @_root_.not_isIndefinitePoint_of_hasPositiveSemidefiniteHessianAt

#check @_root_.hasPositiveSemidefiniteHessianAt_of_not_isIndefinitePoint

#check @_root_.hessianQuadraticAt_smul

#check @_root_.IsNegativeCurvatureDirectionAt.neg

#check @_root_.inner_neg_gradient_nonpos

#check @_root_.isDescentDirectionAt_neg_gradient_of_gradient_ne

#check @_root_.exists_descentPairAt_of_isIndefinitePoint

/-- Chapter03 Definition 3.5.1 (4): in the positive-semidefinite branch of the source
example, if `∇ f x ≠ 0`, then `s = -gradient f x` and `d = 0` form a descent pair. -/
theorem zero_exampleDescentPairAt (f : E → ℝ) (x : E)
    (hpsd : HasPositiveSemidefiniteHessianAt f x) (hgrad : gradient f x ≠ 0) :
    IsDescentPairAt f x (-gradient f x) 0 := by
  -- Use the non-indefinite branch supplied by the positive-semidefinite Hessian.
  refine Or.inr
    { not_indefinite := not_isIndefinitePoint_of_hasPositiveSemidefiniteHessianAt hpsd
      gradient_differentiableAt := hpsd.1
      left_descent := ?_
      inner_right_nonpos := ?_
      hessianQuadratic_eq_zero := ?_ }
  · -- A nonzero gradient makes `-gradient f x` a strict descent direction.
    exact isDescentDirectionAt_neg_gradient_of_gradient_ne f x hgrad
  · -- The zero direction has zero first-order pairing.
    simp
  · -- The zero direction also has zero Hessian quadratic value.
    simp [hessianQuadraticAt]

/-- Chapter03 Definition 3.5.1 (5): in the negative-curvature branch of the source
example, if `u` is an eigenvector for a negative eigenvalue of the Hessian at `x` and
`inner ℝ u (gradient f x) ≠ 0`, then `s = -gradient f x` and
`d = -(Real.sign (inner ℝ u (gradient f x))) • u` form a descent pair. -/
theorem negativeEigenvector_exampleDescentPairAt
    (f : E → ℝ) (x u : E) (μ : ℝ)
    (hμ : μ < 0) (hu_eigen : hessianAt f x u = μ • u)
    (hu_grad : inner ℝ u (gradient f x) ≠ 0) :
    IsDescentPairAt f x (-gradient f x)
      ((-(Real.sign (inner ℝ u (gradient f x)))) • u) := by
  let t := inner ℝ u (gradient f x)
  have ht_ne : t ≠ 0 := hu_grad
  have hu_ne : u ≠ 0 := by
    intro hu0
    exact hu_grad (by simp [hu0])
  have hneg_curv_u : IsNegativeCurvatureDirectionAt f x u :=
    isNegativeCurvatureDirectionAt_of_negative_eigenvector hμ hu_eigen hu_ne
  have hsign_sq : (-(Real.sign t)) ^ 2 = 1 := by
    -- A nonzero real sign is either `-1` or `1`, so its square is `1`.
    rcases Real.sign_apply_eq_of_ne_zero t ht_ne with hsign | hsign <;> simp [hsign]
  refine Or.inl
    { negative_curvature := ?_
      inner_left_nonpos := ?_
      inner_right_nonpos := ?_ }
  · -- Scaling by a unit sign preserves the negative quadratic value.
    rw [isNegativeCurvatureDirectionAt_iff, hessianQuadraticAt_smul, hsign_sq, one_mul]
    simpa [isNegativeCurvatureDirectionAt_iff] using hneg_curv_u
  · -- The left component is again the negative gradient.
    exact inner_neg_gradient_nonpos f x
  · -- The sign choice makes the first-order pairing equal to the negative absolute value.
    have hsign_nonneg : 0 ≤ Real.sign t * t := Real.sign_mul_nonneg t
    calc
      inner ℝ ((-(Real.sign t)) • u) (gradient f x) = -(Real.sign t * t) := by
        simp [t, mul_comm]
      _ ≤ 0 := by
        linarith

/-- Chapter03 Definition 3.5.1 (6): in the orthogonal subcase of the negative-curvature
branch, if `u` is a nonzero eigenvector for a negative eigenvalue of the Hessian at `x`
and `inner ℝ u (gradient f x) = 0`, then both `d = u` and `d = -u` with
`s = -gradient f x` form descent pairs. -/
theorem orthogonalNegativeEigenvector_exampleDescentPairAt
    (f : E → ℝ) (x u : E) (μ : ℝ)
    (hμ : μ < 0) (hu_eigen : hessianAt f x u = μ • u) (hu_ne : u ≠ 0)
    (hu_grad : inner ℝ u (gradient f x) = 0) :
    IsDescentPairAt f x (-gradient f x) u ∧
      IsDescentPairAt f x (-gradient f x) (-u) := by
  have hneg_curv_u : IsNegativeCurvatureDirectionAt f x u :=
    isNegativeCurvatureDirectionAt_of_negative_eigenvector hμ hu_eigen hu_ne
  constructor
  · refine Or.inl
      { negative_curvature := hneg_curv_u
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The left component is again the negative gradient.
      exact inner_neg_gradient_nonpos f x
    · -- Orthogonality gives the required nonpositive pairing for `u`.
      simp [hu_grad]
  · refine Or.inl
      { negative_curvature := hneg_curv_u.neg
        inner_left_nonpos := ?_
        inner_right_nonpos := ?_ }
    · -- The left component is again the negative gradient.
      exact inner_neg_gradient_nonpos f x
    · -- Orthogonality is unchanged after negating the direction.
      have hgrad_comm : inner ℝ (gradient f x) u = 0 := by
        simpa [real_inner_comm] using hu_grad
      rw [real_inner_comm, inner_neg_right, hgrad_comm]
      simp

#check @_root_.not_exists_descentPairAt_iff

end
