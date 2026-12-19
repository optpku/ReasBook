/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.ProjectionLimit

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- Differentiate the multiplier pairing in the Lagrangian with a fixed multiplier. -/
private theorem multiplierPairing_hasFDerivAt
    {c : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)}
    {A : Matrix (Fin n) (Fin m) ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (v : EuclideanSpace ℝ (Fin m))
    (hc : HasFDerivAt c (A.transpose.toEuclideanLin.toContinuousLinearMap) x) :
    HasFDerivAt (fun y => inner ℝ v (c y))
      ((InnerProductSpace.toDual ℝ _) (A.toEuclideanLin v)) x := by
  have hAdj : A.transpose.toEuclideanLin = A.toEuclideanLin.adjoint := by
    simpa using Matrix.toEuclideanLin_conjTranspose_eq_adjoint A
  have hdual : ((InnerProductSpace.toDual ℝ _) v).comp
      A.transpose.toEuclideanLin.toContinuousLinearMap =
      ((InnerProductSpace.toDual ℝ _) (A.toEuclideanLin v)) := by
    ext y
    change inner ℝ v (A.transpose.toEuclideanLin y) = inner ℝ (A.toEuclideanLin v) y
    rw [hAdj, LinearMap.adjoint_inner_right]
  rw [← hdual]
  exact ((InnerProductSpace.toDual ℝ _) v).hasFDerivAt.comp x hc

/-- Helper for Chapter13 Theorem 13.6.8: if a feasible point satisfies the projected-gradient
equation `P̄[A(xStar)] g(xStar) = 0`, then it is stationary for the attached Chapter 8 problem. -/
theorem NoStep2Run.mem_stationaryPoints_of_feasible_projectorGradient_eq_zero
    (method : @NoStep2Run m n)
    (objective : EuclideanSpace ℝ (Fin n) → ℝ)
    {xStar : EuclideanSpace ℝ (Fin n)}
    (hxFeasible : xStar.ofLp ∈ method.constrainedOptimizationProblem objective)
    (hProjector :
      Matrix.toEuclideanLin (powellYuanProjector (method.constraintJacobianAt xStar))
        (method.gradientAt xStar) = 0)
    (hObjectiveGradient : _root_.gradient objective xStar = method.gradientAt xStar)
    (hConstraintJacobian_is_fderiv :
      fderiv ℝ method.constraintResidualAt xStar =
        (Matrix.toEuclideanLin (method.constraintJacobianAt xStar).transpose).toContinuousLinearMap) :
    xStar ∈ method.stationaryPoints objective := by
  let A := method.constraintJacobianAt xStar
  let g := method.gradientAt xStar
  have hL (v : EuclideanSpace ℝ (Fin m)) :
      (method.constrainedOptimizationProblem objective).euclideanLagrangian v.ofLp =
        fun x => objective x - inner ℝ v (method.constraintResidualAt x) := by
    funext x
    change objective x - (∑ i, v i * method.constraintResidualAt x i) = _
    simp [PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  -- The zero-gradient case has the zero multiplier.
  by_cases hg : g = 0
  · refine ⟨(0 : EuclideanSpace ℝ (Fin m)).ofLp,
      hxFeasible, fun i hi => False.elim hi, ?_, fun i hi => False.elim hi⟩
    rw [hL]
    simpa only [inner_zero_left, sub_zero, WithLp.toLp_ofLp] using
      (hObjectiveGradient).trans hg
  have hnormal : g = A.toEuclideanLin (A⁺.toEuclideanLin g) := by
    have h := sub_powellYuanProjector_apply A g
    change (powellYuanProjector A).toEuclideanLin g = 0 at hProjector
    rwa [hProjector, sub_zero] at h
  have hfd : DifferentiableAt ℝ objective xStar := by
    by_contra h
    apply hg
    rw [show g = _ from (hObjectiveGradient).symm, _root_.gradient,
      fderiv_zero_of_not_differentiableAt h, map_zero]
  have hcd : DifferentiableAt ℝ method.constraintResidualAt xStar := by
    by_contra h
    have h0 := hConstraintJacobian_is_fderiv
    rw [fderiv_zero_of_not_differentiableAt h] at h0
    have hAt : A.transpose = 0 := by
      apply Matrix.toEuclideanLin.injective
      rw [map_zero]
      exact congrArg ContinuousLinearMap.toLinearMap h0.symm
    have hA : A = 0 := by simpa using congrArg Matrix.transpose hAt
    apply hg
    simpa [hA] using hnormal
  let v := A⁺.toEuclideanLin g
  refine ⟨v.ofLp, hxFeasible, fun i hi => False.elim hi, ?_, fun i hi => False.elim hi⟩
  rw [hL, WithLp.toLp_ofLp]
  have hf := hasGradientAt_iff_hasFDerivAt.mp hfd.hasGradientAt
  rw [hObjectiveGradient] at hf
  have hc := hcd.hasFDerivAt
  rw [hConstraintJacobian_is_fderiv] at hc
  have hdiff := hf.sub (multiplierPairing_hasFDerivAt v hc)
  change HasFDerivAt _ ((InnerProductSpace.toDual ℝ _) g -
    (InnerProductSpace.toDual ℝ _) (A.toEuclideanLin v)) xStar at hdiff
  rw [← hnormal, sub_self] at hdiff
  rw [_root_.gradient]
  exact (congrArg (InnerProductSpace.toDual ℝ _).symm hdiff.fderiv).trans (map_zero _)

end PowellYuanTrustRegionMethod

end
