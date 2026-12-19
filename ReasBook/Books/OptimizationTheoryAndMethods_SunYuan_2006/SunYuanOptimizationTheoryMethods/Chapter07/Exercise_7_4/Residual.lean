/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Interior
import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Scalar

/-!
# Smoothness, Jacobian and Hessian of the nonzero-residual example

The second component has two continuous derivatives. Its second
derivative vanishes at zero but is not locally Lipschitz there.
-/

open Filter Matrix
open scoped LeastSquares Topology RealInnerProductSpace

noncomputable section

namespace HolderLM

abbrev V := EuclideanSpace ℝ (Fin 1)
abbrev W := EuclideanSpace ℝ (Fin 2)

def lift (x : ℝ) : V := !₂[x]

def r (z : V) : W := !₂[z 0, h (z 0)]

abbrev f := nonlinearLeastSquaresObjective r
abbrev J := residualJacobianMatrix r

theorem smooth : ContDiff ℝ 2 r := by
  have hp : ContDiff ℝ 2 (fun z : V => z 0) := by fun_prop
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact hp
  · exact smooth_h.comp hp

theorem lift_norm (x : ℝ) : ‖lift x‖ = |x| := by
  apply (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq]
  simp [lift]

theorem feq (z : V) : f z = 1/2*((z 0)^2+h (z 0)^2) := by
  change 1/2 * dotProduct (r z) (r z) = _
  simp [dotProduct,Fin.sum_univ_two,r,sq]

theorem bounded (z : V) : Bornology.IsBounded (initialSublevelSet f z) := by
  apply (Metric.isBounded_closedBall (x := (0:V)) (r := √(2*f z))).subset
  intro y hy
  rw [mem_initialSublevelSet, feq] at hy
  rw [Metric.mem_closedBall, dist_zero_right]
  have ht : ‖y‖^2 = (y 0)^2 := by simp [EuclideanSpace.real_norm_sq_eq]
  exact Real.le_sqrt_of_sq_le (by linarith only [hy,ht,sq_nonneg (h (y 0))])

theorem grad_h (x : V) :
    gradient (fun z : V => h (z 0)) x = (-u (x 0)) • lift 1 := by
  have hd := (deriv_h (x 0)).comp_hasFDerivAt (f := fun z : V => z 0) x (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 x 0)
  apply HasGradientAt.gradient
  rw [hasGradientAt_iff_hasFDerivAt]
  have he : (InnerProductSpace.toDual ℝ V) (-u (x 0) • lift 1) =
      -u (x 0) • PiLp.proj 2 (fun _ : Fin 1 => ℝ) 0 := by
    ext v
    simp [InnerProductSpace.toDual_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
      dotProduct, lift, mul_comm]
  rw [he]
  exact hd

theorem hess_h : fderiv ℝ (gradient fun z : V => h (z 0)) (0:V) = 0 := by
  rw [funext grad_h]
  have hd : HasDerivAt u 0 ((0:V) 0) := deriv_u_zero
  have hf := hd.comp_hasFDerivAt (f := fun z : V => z 0) (0:V) (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (0:V) 0)
  simpa using (hf.neg.smul_const (lift 1)).fderiv

theorem corr : S[r]((0:V)) = 0 := by
  have hh : residualCoordinateHessianMatrix r 1 0 = 0 := by
    unfold residualCoordinateHessianMatrix
    change LinearMap.toMatrix _ _ (fderiv ℝ (gradient fun z : V => h (z 0)) (0:V)).toLinearMap = 0
    rw [hess_h]
    simp
  rw [leastSquaresCorrectionMatrix, Fin.sum_univ_two, hh, smul_zero, add_zero]
  change ((0:V) 0) • _ = _
  simp

theorem jac (x : V) (i : Fin 2) :
    J x i 0 = ![1,-u (x 0)] i := by
  let e := EuclideanSpace.basisFun (Fin 1) ℝ 0
  have he : e 0 = 1 := by simp [e, EuclideanSpace.basisFun_apply]
  have hd := (PiLp.hasFDerivAt_apply (𝕜 := ℝ) 2 (r x) i).comp x
    (smooth.differentiable (by norm_num) x).hasFDerivAt
  have hd' : HasDerivAt (fun t : ℝ => r (x+t • e) i) ((fderiv ℝ r x e) i) 0 :=
    hd.hasLineDerivAt e
  unfold J residualJacobianMatrix
  rw [LinearMap.toMatrix_apply]
  change (fderiv ℝ r x e) i = _
  apply hd'.unique
  have hp : HasDerivAt (fun t : ℝ => (x+t • e) 0) 1 0 := by
    simpa [he] using ((hasDerivAt_id' (0 : ℝ)).const_add (x 0))
  fin_cases i
  · exact hp
  · have hg : HasDerivAt h (-u (x 0)) ((x+(0:ℝ) • e) 0) := by simpa using deriv_h (x 0)
    change HasDerivAt (h ∘ fun t : ℝ => (x+t • e) 0) (-u (x 0)) 0
    simpa only [mul_one] using hg.comp (h := fun t : ℝ => (x+t • e) 0) 0 hp

theorem positive : (G[r]((0:V))).PosDef := by
  have he : G[r]((0:V)) = 1 := by
    rw [leastSquaresHessianMatrix, corr, add_zero]
    change (J 0).transpose * J 0 = 1
    ext i j
    fin_cases i
    fin_cases j
    simp [Matrix.mul_apply, Fin.sum_univ_two, jac]
  rw [he]
  exact PosDef.one

theorem nonzero : r 0 ≠ 0 := by
  intro he
  have hz := congrArg (fun z : W => z 1) he
  simp [r] at hz

end HolderLM
