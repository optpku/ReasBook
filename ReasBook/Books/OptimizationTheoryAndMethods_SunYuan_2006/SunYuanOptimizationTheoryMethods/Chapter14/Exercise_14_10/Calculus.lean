/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter14.Exercise_14_10.Data

/-! # The two component Hessians and the scalar trust-region model -/

noncomputable section

namespace SunYuan1410

abbrev V := EuclideanSpace ℝ (Fin 2)
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

def pt (x y : ℝ) : V := !₂[x, y]

@[simp] theorem pt_zero (x y : ℝ) : pt x y 0 = x := rfl
@[simp] theorem pt_one (x y : ℝ) : pt x y 1 = y := rfl

@[simp] theorem pt_add (x y u v : ℝ) : pt x y + pt u v = pt (x+u) (y+v) := by
  ext i
  fin_cases i <;> rfl

theorem scalar_inner (u v : V) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

/-- Twice the coefficient of the scalar quadratic in the lower right corner. -/
def quad (q : ℝ) : Mat := !![(0 : ℝ), 0; 0, 2*q]

theorem first_grad (x : V) :
    gradient exercise1410FirstBranch x = pt 1 (-(2*x 1)) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! exercise1410FirstBranch_hasFDerivAt x using 1
  · ext y
    simp [InnerProductSpace.toDual_apply_apply, scalar_inner, sub_eq_add_neg]

theorem second_grad (ε : ℝ) (x : V) :
    gradient (exercise1410SecondBranch ε) x = pt (-1) (2*(1+ε)*x 1) := by
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  convert! exercise1410SecondBranch_hasFDerivAt ε x using 1
  · ext y
    simp [InnerProductSpace.toDual_apply_apply, scalar_inner]

theorem hessian_eq {f : V → ℝ} {a q : ℝ}
    (h : ∀ x : V, gradient f x = pt a (2 * q * x 1)) (x : V) :
    hessianMatrixAt f x = quad q := by
  let L := (Matrix.toEuclideanLin (quad q)).toContinuousLinearMap
  have he : gradient f = fun y => pt a 0 + L y := by
    funext y
    rw [h]
    ext i
    fin_cases i <;>
      simp [L, quad, Matrix.toEuclideanLin, Matrix.toLpLin_apply, dotProduct, Fin.sum_univ_two]
  have he' : hessianAt f x = L := by
    rw [hessianAt, he]
    exact (L.hasFDerivAt.const_add (pt a 0)).fderiv
  rw [hessianMatrixAt, he']
  exact (Matrix.toEuclideanCLM : Mat ≃⋆ₐ[ℝ] V →L[ℝ] V).symm_apply_apply (quad q)

def problem (b : ℝ) := exercise1410Problem (2*b)

theorem component_hessians (b : ℝ) (x : V) :
    hessianMatrixAt (fun y : V => (problem b).smoothMap y 0) x = quad (-1) ∧
    hessianMatrixAt (fun y : V => (problem b).smoothMap y 1) x = quad (1+2*b) := by
  constructor
  · change hessianMatrixAt exercise1410FirstBranch x = _
    apply hessian_eq (a := 1)
    intro y
    rw [first_grad]
    congr 1
    ring
  · change hessianMatrixAt (exercise1410SecondBranch (2*b)) x = _
    exact hessian_eq (second_grad _) x

/-- Half the curvature in the second coordinate. -/
def coeff (b : ℝ) (w : V) := -w 0 + (1+2*b) * w 1

theorem hessian_formula (b : ℝ) (x w : ℕ → V) (k : ℕ) :
    CompositeNonsmoothTrustRegion.hessianApproximationAt (problem b) x w k =
      quad (coeff b (w (k-1))) := by
  change (∑ i : Fin 2, w (k-1) i • hessianMatrixAt
    (fun z : V => (problem b).smoothMap z i) (x k)) = _
  rw [Fin.sum_univ_two, (component_hessians b (x k)).1, (component_hessians b (x k)).2]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quad, coeff]
  ring

/-- The value of the maximum as a function of the first coordinate and
the square of the second coordinate, or its affine approximation. -/
def val (b x s : ℝ) : ℝ := max (1+x-s) (1-x+(1+2*b)*s)

def model (b x y q u v : ℝ) := val b (x+u) (y^2+2*y*v) + q*v^2

theorem model_zero (b x y q : ℝ) : model b x y q 0 0 = val b x (y^2) := by
  simp [model]

theorem objective_eq (b x y : ℝ) : problem b (pt x y) = val b x (y^2) := by
  rw [problem, exercise1410Problem_apply]
  rfl

theorem trial_eq (b x y u v : ℝ) :
    compositeNonsmoothTrialValue (problem b) (pt x y) (pt u v) =
      pt (1+(x+u)-(y^2+2*y*v)) (1-(x+u)+(1+2*b)*(y^2+2*y*v)) := by
  unfold compositeNonsmoothTrialValue problem
  change exercise1410SmoothMap (2*b) (pt x y) +
    fderiv ℝ (exercise1410SmoothMap (2*b)) _ _ = _
  rw [exercise1410SmoothMap_fderiv_eq_jacobian]
  ext i
  fin_cases i <;> simp [exercise1410SmoothMap, exercise1410FirstBranch,
    exercise1410SecondBranch, Matrix.toEuclideanLin, Matrix.toLpLin_apply, pt] <;> ring

theorem model_eq (b x y q : ℝ) (d : V) :
    compositeNonsmoothTrustRegionModel (problem b) (pt x y) (quad q) d =
      model b x y q (d 0) (d 1) := by
  rw [compositeNonsmoothTrustRegionModel_apply]
  have hJ : compositeNonsmoothJacobianTranspose (problem b).smoothMap (pt x y) =
      !![(1 : ℝ), -1; -(2*y), 2*(1+2*b)*y] := exercise1410JacobianTranspose_eq _ _
  rw [hJ]
  simp [problem, exercise1410Problem, exercise1410SmoothMap, exercise1410FirstBranch,
    exercise1410SecondBranch, exercise1410OuterMax, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, model, val, quad, pt]
  congr 1
  · congr 1 <;> ring
  · ring

end SunYuan1410
