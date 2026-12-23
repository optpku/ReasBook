/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Theorem_13_6_8.Compactness
import ReasLib.Analysis.Matrix.ColumnSpaceLimit

noncomputable section

open Filter
open scoped Matrix Matrix.Norms.L2Operator PowellYuan1364

section

variable {m n : ℕ}

namespace PowellYuanTrustRegionMethod

/-- The normal component of a vector, expressed before applying any limits. -/
theorem sub_powellYuanProjector_apply (A : Matrix (Fin n) (Fin m) ℝ)
    (g : EuclideanSpace ℝ (Fin n)) :
    g - (powellYuanProjector A).toEuclideanLin g =
      A.toEuclideanLin (A⁺.toEuclideanLin g) := by
  ext i
  simp [powellYuanProjector_eq, Matrix.toEuclideanLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, Matrix.mulVec_mulVec]

/-- Helper for Chapter13 Theorem 13.6.8: if a shifted residual-vanishing subsequence converges to
`xStar ∈ ω`, then the limiting first-order data satisfy the projector equation
`P̄[A(xStar)] g(xStar) = 0`. -/
theorem NoStep2Run.projectorGradient_eq_zero_of_convergentShiftedResidualSubsequence
    (method : @NoStep2Run m n)
    (h1362 : method.satisfiesAssumption1362)
    {xStar : EuclideanSpace ℝ (Fin n)}
    {φ : ℕ → ℕ}
    (hxStar : xStar ∈ h1362.omega)
    (hObjectiveGradientContinuousOn :
      ContinuousOn method.gradientAt h1362.omega)
    (hConstraintJacobianContinuousOn :
      ContinuousOn method.constraintJacobianAt h1362.omega)
    (hIter :
      Tendsto (fun k : ℕ ↦ method.iterate (φ k + 1)) atTop (nhds xStar))
    (hResidual :
      Tendsto
        (fun k : ℕ ↦ method.projectedGradientResidualAt (φ k + 1))
        atTop
        (nhds 0)) :
    Matrix.toEuclideanLin (powellYuanProjector (method.constraintJacobianAt xStar))
      (method.gradientAt xStar) = 0 := by
  let X k := method.iterate (φ k + 1)
  let A k := method.constraintJacobian (φ k + 1)
  let g k := method.gradient (φ k + 1)
  let r k := (powellYuanProjector (A k)).toEuclideanLin (g k)
  have hX : Tendsto X atTop (nhdsWithin xStar h1362.omega) :=
    tendsto_nhdsWithin_iff.mpr ⟨hIter, Eventually.of_forall fun k =>
      h1362.iterate_mem_omega (φ k + 1) (by omega)⟩
  have hA : Tendsto A atTop (nhds (method.constraintJacobianAt xStar)) := by
    apply ((hConstraintJacobianContinuousOn xStar hxStar).tendsto.comp hX).congr'
    exact Eventually.of_forall fun k =>
      (method.constraintJacobian_eq_at (show 1 ≤ φ k + 1 by omega)).symm
  have hg : Tendsto g atTop (nhds (method.gradientAt xStar)) := by
    apply ((hObjectiveGradientContinuousOn xStar hxStar).tendsto.comp hX).congr'
    exact Eventually.of_forall fun k =>
      (method.gradient_eq_at (show 1 ≤ φ k + 1 by omega)).symm
  have hr : Tendsto r atTop (nhds 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun i => norm_nonneg _) (fun i => ?_) hResidual
    exact le_add_of_nonneg_left (norm_nonneg _)
  -- Pass to the limit only in the normal components. No continuity of a
  -- generalized inverse at a rank change is required.
  have hN : Tendsto (fun k => g k - r k) atTop (nhds (method.gradientAt xStar)) := by
    simpa using hg.sub hr
  have hN' : Tendsto (fun k => A k *ᵥ ((A k)⁺ *ᵥ (g k).ofLp)) atTop
      (nhds (method.gradientAt xStar).ofLp) := by
    apply ((PiLp.continuous_ofLp 2 _).continuousAt.tendsto.comp hN).congr'
    filter_upwards with k
    exact congrArg WithLp.ofLp (sub_powellYuanProjector_apply (A k) (g k))
  have hBA := pseudoinverse_mul_self_of_fullColumnRank
    (method.constraintJacobianAt xStar) (h1362.jacobian_fullColumnRank _ hxStar)
  have hlim := Matrix.mulVec_leftInverse_of_tendsto_mulVec hBA hA hN'
  rw [powellYuanProjector_eq, Matrix.toEuclideanLin_apply, Matrix.sub_mulVec,
    Matrix.one_mulVec, ← Matrix.mulVec_mulVec, hlim, sub_self]
  rfl

end PowellYuanTrustRegionMethod

end
