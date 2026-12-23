/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_15
import SunYuanOptimizationTheoryMethods.Chapter05.HessianBFGSMethod

noncomputable section

open scoped Matrix.Norms.L2Operator MatrixOrder
variable {n : ℕ}
local notation "Point" => EuclideanSpace ℝ (Fin n)

/-- Helper for Chapter05 Theorems 5.4.21–22: a nonstationary stopping-aware DFP iteration stage has
positive quadratic curvature with respect to the current Hessian approximation. -/
theorem DFPHessianIteration.step_quadratic_pos
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianIteration D f) (k : ℕ) (hg : A.g k ≠ 0) :
    0 < dotProduct
      (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) := by
  have hstep_ne : (A.x (k + 1)).ofLp - (A.x k).ofLp ≠ 0 := by
    intro hstep_zero
    have hstep : A.x (k + 1) - A.x k = 0 := by
      simpa using congrArg (WithLp.toLp 2) hstep_zero
    have hcurv := A.secant_curvature_pos k hg
    simp [hstep] at hcurv
  change 0 <
    dotProduct
      ((A.x (k + 1)).ofLp - (A.x k).ofLp)
      ((A.B k).mulVec ((A.x (k + 1)).ofLp - (A.x k).ofLp))
  exact (A.matrices_posDef k).dotProduct_mulVec_pos hstep_ne

/-- Helper for Chapter05 Theorems 5.4.21–22: every nonstationary stage of a stopping-aware
Hessian-side DFP iteration satisfies the inverse-form secant equation on the transported
quasi-Newton owner. -/
theorem DFPHessianIteration.quasiNewtonEquation_of_not_zero
    {D : Set Point} {f : Point → ℝ}
    (A : DFPHessianIteration D f) {k : ℕ} (hg : A.g k ≠ 0) :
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
  refine satisfiesQuasiNewtonEquation_of_mul_eq_one hMul ?_
  refine satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff.mpr ?_
  let s : Point := A.x (k + 1) - A.x k
  let y : Point := A.g (k + 1) - A.g k
  have hsy : dotProduct s y ≠ 0 := ne_of_gt (A.secant_curvature_pos k hg)
  have hBs : dotProduct s (Matrix.toEuclideanLin (A.B k) s) ≠ 0 := by
    exact ne_of_gt (A.step_quadratic_pos k hg)
  rw [A.dfp_update k hg, jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate]
  simpa [s, y, Matrix.mulVec_sub] using
    congrArg WithLp.ofLp <|
      bfgsHessianUpdate_mulVec (A.B k) s y
        (by simpa [dotProduct_comm] using hsy) hBs

/-- Helper for Chapter05 Theorems 5.4.21–22: the stopping-aware Hessian-side DFP iteration has the
canonical inverse-form quasi-Newton owner obtained by freezing the full DFP step and the
stationary continuation into `GeneralQuasiNewtonMethod`. -/
abbrev DFPHessianIteration.toGeneralQuasiNewtonMethod
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianIteration D f) :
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
    update := fun k hk ↦ by
      have hg : A.g k ≠ 0 := by
        exact norm_pos_iff.mp (by simpa using hk)
      change A.x (k + 1) = A.x k + (1 : ℝ) • (-Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k))
      simpa [sub_eq_add_neg] using A.step_eq k hg
    stationaryContinuation := fun k hk ↦ by
      have hg : A.g k = 0 := by
        exact norm_eq_zero.mp (le_antisymm hk (norm_nonneg _))
      exact (A.stationaryContinuation k hg).1
    quasiNewtonEquation := fun k hk ↦ by
      have hg : A.g k ≠ 0 := by
        exact norm_pos_iff.mp (by simpa using hk)
      simpa using A.quasiNewtonEquation_of_not_zero hg }

@[simp] theorem DFPHessianIteration.toGeneralQuasiNewtonMethod_matrix0
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianIteration D f) :
    A.toGeneralQuasiNewtonMethod.matrix0 = (A.B0)⁻¹ := by
  simp [GeneralQuasiNewtonMethod.matrix0, GeneralQuasiNewtonMethod.matrix]

/-- Retain the full-step interface for trajectories without a stationary iterate. -/
abbrev DFPHessianRun.toGeneralQuasiNewtonMethod
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianRun D f) :
    GeneralQuasiNewtonMethod f :=
  A.toDFPHessianIteration.toGeneralQuasiNewtonMethod
