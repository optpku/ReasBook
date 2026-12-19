/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter07.Exercise_7_4.Interior

/-! # Full Cauchy decrease and linear convergence in Exercise 7.4 -/

noncomputable section

open Filter Matrix
open scoped LeastSquares Topology RealInnerProductSpace

namespace CauchyLM

abbrev V := EuclideanSpace ℝ (Fin 2)

def D : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![1,2]

def R : V →L[ℝ] V := D.toEuclideanLin.toContinuousLinearMap

abbrev f := nonlinearLeastSquaresObjective R
abbrev J := residualJacobianMatrix (R : V → V)

theorem smooth : ContDiff ℝ 2 (R : V → V) := R.contDiff

theorem jac (x : V) : J x = D := by
  unfold J residualJacobianMatrix
  rw [R.fderiv]
  change LinearMap.toMatrix _ _ (D.toEuclideanLin) = D
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.toMatrix_toLin]

theorem feq (x : V) : f x = 1/2*(x 0^2+4*x 1^2) := by
  unfold f nonlinearLeastSquaresObjective
  change 1/2 * dotProduct (R x).ofLp (R x).ofLp = _
  simp [R, D, toEuclideanLin, toLpLin_apply, mulVec_diagonal, dotProduct, Fin.sum_univ_two]
  ring

theorem norm_sq (x : V) : ‖x‖^2 = x 0^2 + x 1^2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

theorem bounded (x : V) : Bornology.IsBounded (initialSublevelSet f x) := by
  apply (Metric.isBounded_closedBall (x := (0:V)) (r := 2*‖x‖)).subset
  intro v hv
  rw [Metric.mem_closedBall, dist_zero_right]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mem_initialSublevelSet, feq, feq] at hv
  rw [mul_pow, norm_sq, norm_sq]
  linarith only [hv, sq_nonneg (v 1), sq_nonneg (x 0)]

theorem corr : S[R]((0 : V)) = 0 := by simp [leastSquaresCorrectionMatrix]

theorem positive : (G[R]((0 : V))).PosDef := by
  rw [leastSquaresHessianMatrix, corr, add_zero]
  change ((J 0).transpose * J 0).PosDef
  rw [jac, D, diagonal_transpose, diagonal_mul_diagonal]
  exact PosDef.diagonal (by intro i; fin_cases i <;> norm_num)

abbrev P (x : V) := leastSquaresTrustRegionSubproblem (J x) (R x) 2 (by norm_num)

theorem gradient (x : V) : (P x).gradient = !₂[x 0, 4*x 1] := by
  rw [P, jac]
  ext i
  fin_cases i <;> simp [leastSquaresTrustRegionSubproblem, trustRegionLevenbergMarquardtGradient,
    R, D, toEuclideanLin, toLpLin_apply, mulVec_diagonal]
  all_goals norm_num

theorem quad (x v : V) : (P x).quadraticModel v = f (x+v) := by
  rw [TrustRegionSubproblem.quadraticModel, gradient, P, jac, feq]
  simp [leastSquaresTrustRegionSubproblem, R, D, toEuclideanLin, toLpLin_apply, mulVec_diagonal, norm_sq,
    dotProduct, Fin.sum_univ_two, diagonal_mul_diagonal]
  ring

def X (k : ℕ) : V := !₂[(3/5:ℝ)^k, (-3/5:ℝ)^k / 4]

def d (k : ℕ) := (-2/5 : ℝ) • (P (X k)).gradient

theorem alternates (k : ℕ) : ((-3/5:ℝ)^k)^2 = ((3/5:ℝ)^k)^2 := by
  rw [pow_right_comm, pow_right_comm (3/5:ℝ) k]
  norm_num

theorem update (k : ℕ) : X (k+1) = X k + d k := by
  rw [d, gradient]
  ext i
  fin_cases i <;> simp [X, pow_succ] <;> ring

theorem size (k : ℕ) : ‖X k‖^2 = 17/16 * ((3/5:ℝ)^k)^2 := by
  rw [norm_sq]
  simp [X]
  linear_combination 1/16 * alternates k

theorem gradient_size (k : ℕ) : ‖(P (X k)).gradient‖^2 = 2*((3/5:ℝ)^k)^2 := by
  rw [gradient, norm_sq]
  simp [X]
  linear_combination alternates k

theorem interior (k : ℕ) : ‖d k‖ < 2 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [d, norm_smul, Real.norm_eq_abs, mul_pow, gradient_size]
  norm_num
  have h := pow_le_one₀ (show (0:ℝ) ≤ 3/5 by norm_num) (by norm_num) (n := k*2)
  rw [pow_mul] at h
  linarith

theorem ray (k : ℕ) (t : ℝ) :
    (P (X k)).quadraticModel (t • (P (X k)).gradient) =
      (3/5:ℝ)^(2*k) * (9/40 + 5/2 * (t+2/5)^2) := by
  rw [quad, gradient, feq, mul_comm 2 k, pow_mul]
  simp [X]
  linear_combination (1/8 * (1+4*t)^2) * (alternates k)

theorem value (k : ℕ) : f (X k) = 5/8*((3/5:ℝ)^k)^2 := by
  rw [feq]
  simp [X]
  linear_combination 1/8 * alternates k

theorem grad_ne (k : ℕ) : (P (X k)).gradient ≠ 0 := by
  intro h
  have ht := gradient_size k
  rw [h, norm_zero] at ht
  norm_num at ht

theorem feasible (k : ℕ) : d k ∈ (P (X k)).feasibleSet := by
  rw [TrustRegionSubproblem.feasibleSet, Metric.mem_closedBall, dist_zero_right]
  exact (interior k).le

/-- The chosen step is exactly the Cauchy point, even though the
subproblem minimizer would solve the original problem in one step. -/
theorem cauchy (k : ℕ) : (P (X k)).cauchyPoint = d k := by
  let p := P (X k)
  have hg : 0 < ‖p.gradient‖ := norm_pos_iff.mpr (grad_ne k)
  have hr : d k ∈ p.gradientRayFeasibleSet := by
    refine ⟨feasible k, ‖p.gradient‖/5, by positivity, ?_⟩
    rw [p.gradientBoundaryStep_eq_of_ne_zero (grad_ne k), smul_smul]
    change (-2/5:ℝ) • p.gradient = (‖p.gradient‖/5 * -(2/‖p.gradient‖)) • p.gradient
    congr 1
    field_simp
  have hm := p.cauchyPoint_isCauchyPointOnGradientRay.2 hr
  let t := -(p.cauchyPointScale * p.radius / ‖p.gradient‖)
  have he : p.cauchyPoint = t • p.gradient := p.cauchyPoint_eq_of_ne_zero (grad_ne k)
  rw [he] at hm
  change (P (X k)).quadraticModel (t • (P (X k)).gradient) ≤
    (P (X k)).quadraticModel ((-2/5:ℝ) • (P (X k)).gradient) at hm
  rw [ray, ray] at hm
  have hq := le_of_mul_le_mul_left hm (by positivity)
  have ht : t+2/5 = 0 := sq_eq_zero_iff.mp (by linarith only [hq, sq_nonneg (t+2/5)])
  have hs : t = -2/5 := by linarith
  rw [show (P (X k)).cauchyPoint = t • (P (X k)).gradient from he, hs]
  rfl

theorem approx (k : ℕ) : (P (X k)).isApproximateSolution 1 (d k) := by
  exact ⟨feasible k, Or.inl (by rw [TrustRegionSubproblem.hasCauchyModelUpperBound,cauchy])⟩

theorem ratio (k : ℕ) : (P (X k)).reductionRatio (X k) f (d k) = 1 := by
  rw [TrustRegionSubproblem.reductionRatio, TrustRegionSubproblem.actualReduction,
    TrustRegionSubproblem.predictedReduction, quad, quad, add_zero]
  apply div_self
  rw [← update, value, value, pow_succ _ k]
  have hp : 0 < ((3/5:ℝ)^k)^2 := by positivity
  apply ne_of_gt
  linarith only [hp]

def run := InexactLM.make R X d 1 ⟨zero_lt_one, le_rfl⟩ approx
  (fun k => le_of_le_of_eq (by norm_num) (ratio k).symm) interior update

theorem active (k : ℕ) : run.activeAt k := norm_pos_iff.mpr (grad_ne k)

theorem stopping : run.IsExactStoppingRun :=
  ⟨rfl, fun k h => (not_lt_of_ge h (active k)).elim⟩

theorem size_pos (k : ℕ) : 0 < ‖X k‖ := by
  have h : 0 < ‖X k‖^2 := by rw [size]; positivity
  exact (norm_nonneg _).lt_of_ne (fun he => by rw [← he] at h; norm_num at h)

theorem linear_rate (k : ℕ) : ‖X (k+1)‖ = (3/5:ℝ) * ‖X k‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [size, mul_pow, size, pow_succ]
  ring

theorem converges : Tendsto X atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  have ht : Tendsto (fun k => ‖X k‖^2) atTop (𝓝 0) := by
    simp_rw [size]
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (3/5:ℝ)) (by norm_num) (by norm_num)).pow 2).const_mul (17/16)
  simpa using ht.sqrt

/-- Chapter 7, Exercise 4. The strongest Cauchy-decrease fraction still
permits a strictly linear run with bounded level set, zero residual,
positive definite Hessian, and no rejected trial. -/
theorem counterexample :
    run.β₂ = 1 ∧ run.IsExactStoppingRun ∧ (∀ k, run.activeAt k) ∧
    (∀ k, run.step k (run.acceptIndex k) = (P (run.x k)).cauchyPoint) ∧
    ContDiff ℝ 2 (nonlinearLeastSquaresObjective R) ∧
    Bornology.IsBounded (initialSublevelSet f run.x0) ∧
    R 0 = 0 ∧ (G[R]((0 : V))).PosDef ∧ S[R]((0 : V)) = 0 ∧
    Tendsto run.x atTop (𝓝 0) ∧ ¬HasQuadraticConvergenceTo run.x 0 :=
  ⟨rfl, stopping, active, fun k => (cauchy k).symm, smooth.nonlinearLeastSquaresObjective,
    bounded _, map_zero _, positive, corr, converges,
    InexactLM.not_quadratic (by norm_num : (0:ℝ) < 3/5) size_pos linear_rate⟩

end CauchyLM
