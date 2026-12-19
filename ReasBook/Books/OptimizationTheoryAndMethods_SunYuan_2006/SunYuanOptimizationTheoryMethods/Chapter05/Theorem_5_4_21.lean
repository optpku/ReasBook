/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.HessianBFGSMethod
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_20
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_21.Bridge

noncomputable section

section Chapter05Theorem5421

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)
local notation "MatrixN" => Matrix (Fin n) (Fin n) ℝ

namespace DFPHessianRun

@[simp] theorem toGeneralQuasiNewtonMethod_hessian
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianRun D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.hessian k = A.B k := by
  let _ := (A.matrices_posDef k).isUnit.invertible
  simp [GeneralQuasiNewtonMethod.hessian, GeneralQuasiNewtonMethod.matrix,
    DFPHessianRun.toGeneralQuasiNewtonMethod, DFPHessianIteration.toGeneralQuasiNewtonMethod,
    DFPHessianRun.toDFPHessianIteration]

@[simp] theorem toGeneralQuasiNewtonMethod_hessian0
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianRun D f) :
    A.toGeneralQuasiNewtonMethod.hessian 0 = A.B0 := by
  simp

/-- A Hessian-side DFP run is the same mathematical data as a full-step Hessian-side BFGS run
on the canonical quasi-Newton owner, because the update in `Lemma_5_4_19` is already the
canonical `bfgsHessianUpdate`. -/
theorem isFullStepHessianBFGSOn_toGeneralQuasiNewtonMethod
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianRun D f) :
    A.toGeneralQuasiNewtonMethod.IsFullStepHessianBFGSOn D where
  iterates_mem := A.iterates_mem
  hessian_posDef k := by
    simpa using A.toGeneralQuasiNewtonMethod_hessian k ▸ A.matrices_posDef k
  full_step k := by
    simpa using! A.step_eq k
  secant_curvature_pos := A.secant_curvature_pos
  bfgs_update k := by
    simpa using! A.dfp_update k

end DFPHessianRun

namespace GeneralQuasiNewtonMethod

/-- A full-step Hessian-side BFGS run on the canonical quasi-Newton owner can be viewed as the
Hessian-side run object already used in the Chapter 5 DFP local-convergence files. -/
def toDFPHessianRun
    {D : Set Point} {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f)
    (hA : A.IsFullStepHessianBFGSOn D) :
    DFPHessianRun D f :=
  { B0 := A.hessian 0
    x := A
    B := A.hessian
    g := A.g
    B_zero := rfl
    iterates_mem := hA.iterates_mem
    hasGradientAt := A.hasGradientAt
    matrices_posDef := hA.hessian_posDef
    step_eq := fun k ↦ by
      let _ := (hA.hessian_posDef k).isUnit.invertible
      have hMatrixPosDef : (A.matrix k).PosDef := by
        simpa [GeneralQuasiNewtonMethod.hessian] using (hA.hessian_posDef k).inv
      let _ := hMatrixPosDef.isUnit.invertible
      have hmatrix :
          Matrix.toEuclideanLin ((A.hessian k)⁻¹) = (A.matrix k).toEuclideanLin := by
        simp [GeneralQuasiNewtonMethod.hessian]
      rw [hmatrix]
      exact hA.full_step k
    secant_curvature_pos := hA.secant_curvature_pos
    dfp_update := fun k ↦ by
      let _ := (hA.hessian_posDef k).isUnit.invertible
      let _ := (hA.hessian_posDef (k + 1)).isUnit.invertible
      simpa [GeneralQuasiNewtonMethod.hessian] using hA.bfgs_update k }

@[simp] theorem toDFPHessianRun_coe_apply
    {D : Set Point} {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f)
    (hA : A.IsFullStepHessianBFGSOn D) (k : ℕ) :
    A.toDFPHessianRun hA k = A k :=
  rfl

@[simp] theorem toDFPHessianRun_x0
    {D : Set Point} {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f)
    (hA : A.IsFullStepHessianBFGSOn D) :
    (A.toDFPHessianRun hA).x0 = A.x0 :=
  rfl

@[simp] theorem toDFPHessianRun_B0
    {D : Set Point} {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f)
    (hA : A.IsFullStepHessianBFGSOn D) :
    (A.toDFPHessianRun hA).B0 = A.hessian 0 :=
  rfl

end GeneralQuasiNewtonMethod

/-- The full-step equations apply up to stationarity. After a zero gradient keep
the point and Hessian fixed. This includes starts exactly at a minimizer. -/
structure GeneralQuasiNewtonMethod.IsFullStepHessianBFGSUntilStationary
    {f : Point → ℝ} (D : Set Point) (A : GeneralQuasiNewtonMethod f) : Prop where
  iterates_mem : ∀ k : ℕ, A k ∈ D
  hessian_posDef : ∀ k : ℕ, (A.hessian k).PosDef
  stopped : ∀ k : ℕ, A.g k = 0 → A (k+1) = A k ∧ A.hessian (k+1) = A.hessian k
  step : ∀ k : ℕ, A.g k ≠ 0 →
    A (k+1) = A k - Matrix.toEuclideanLin ((A.hessian k)⁻¹) (A.g k)
  curvature : ∀ k : ℕ, A.g k ≠ 0 →
    0 < dotProduct (A (k+1) - A k) (A.g (k+1) - A.g k)
  update : ∀ k : ℕ, A.g k ≠ 0 →
    A.hessian (k+1) = bfgsHessianUpdate (A.hessian k) (A (k+1) - A k)
      (A.g (k+1) - A.g k)

@[simp] theorem DFPHessianIteration.toGeneralQuasiNewtonMethod_hessian
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianIteration D f) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod.hessian k = A.B k := by
  let _ := (A.matrices_posDef k).isUnit.invertible
  simp [GeneralQuasiNewtonMethod.hessian, GeneralQuasiNewtonMethod.matrix,
    DFPHessianIteration.toGeneralQuasiNewtonMethod]

theorem DFPHessianIteration.isFullStepHessianBFGSUntilStationary
    {D : Set Point} {f : Point → ℝ} (A : DFPHessianIteration D f) :
    A.toGeneralQuasiNewtonMethod.IsFullStepHessianBFGSUntilStationary D where
  iterates_mem := A.iterates_mem
  hessian_posDef k := by rw [A.toGeneralQuasiNewtonMethod_hessian]; exact A.matrices_posDef k
  stopped k hk := by
    rw [A.toGeneralQuasiNewtonMethod_hessian,A.toGeneralQuasiNewtonMethod_hessian]
    exact A.stationaryContinuation k hk
  step k hk := by rw [A.toGeneralQuasiNewtonMethod_hessian]; exact A.step_eq k hk
  curvature := A.secant_curvature_pos
  update k hk := by
    rw [A.toGeneralQuasiNewtonMethod_hessian,A.toGeneralQuasiNewtonMethod_hessian]
    exact (A.dfp_update k hk).trans (jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate _ _ _)

def GeneralQuasiNewtonMethod.toHessianIteration
    {D : Set Point} {f : Point → ℝ} (A : GeneralQuasiNewtonMethod f)
    (hA : A.IsFullStepHessianBFGSUntilStationary D) : DFPHessianIteration D f where
  x0 := A.x0
  B0 := A.hessian 0
  x := A.x
  B := A.hessian
  g := A.g
  x_zero := rfl
  B_zero := rfl
  iterates_mem := hA.iterates_mem
  hasGradientAt := A.hasGradientAt
  matrices_posDef := hA.hessian_posDef
  stationaryContinuation := hA.stopped
  step_eq := hA.step
  secant_curvature_pos := hA.curvature
  dfp_update k hk := by
    rw [jacobianStoppingDfpHessianUpdate_eq_bfgsHessianUpdate]
    exact hA.update k hk

theorem GeneralQuasiNewtonMethod.IsFullStepHessianBFGSOn.untilStationary
    {D : Set Point} {f : Point → ℝ} {A : GeneralQuasiNewtonMethod f}
    (hA : A.IsFullStepHessianBFGSOn D) :
    A.IsFullStepHessianBFGSUntilStationary D where
  iterates_mem := hA.iterates_mem
  hessian_posDef := hA.hessian_posDef
  stopped k hk := False.elim ((A.toDFPHessianRun hA).gradient_ne_zero k hk)
  step k _ := (A.toDFPHessianRun hA).step_eq k
  curvature k _ := hA.secant_curvature_pos k
  update k _ := hA.bfgs_update k

/-- Sun–Yuan, Theorem 5.4.21. The Hessian update used in the small-start theorem
is definitionally BFGS (5.1.45). Existence allows a stationary continuation. Every
trajectory with the prescribed data, including every strictly active run, satisfies
the superlinear rate. -/
theorem bfgsMethod_tendsto_and_superlinear_of_small_initial_errors
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ (x0 : Point) (B0 : MatrixN),
      ‖x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (B0 - dfpReferenceHessian h) < δ →
      B0.PosDef →
      (∃ A : GeneralQuasiNewtonMethod f, A.x0 = x0 ∧ A.hessian 0 = B0 ∧
        A.IsFullStepHessianBFGSUntilStationary D) ∧
      ∀ A : GeneralQuasiNewtonMethod f, A.x0 = x0 → A.hessian 0 = B0 →
        A.IsFullStepHessianBFGSUntilStationary D → HasSuperlinearConvergenceTo A h.xStar := by
  obtain ⟨ε,hε,δ,hδ,hsmall⟩ :=
    dfpMethod_tendsto_and_superlinear_of_small_initial_errors D f h h_oneThird
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro x0 B0 hx0 hB0 hp
  have hdfp := hsmall x0 B0 hx0 hB0 hp
  constructor
  · obtain ⟨A,hx,hB,_⟩ := hdfp.to_exists_and_forall.1
    refine ⟨A.toGeneralQuasiNewtonMethod,?_,?_,A.isFullStepHessianBFGSUntilStationary⟩
    · exact A.x_zero.trans hx
    · rw [A.toGeneralQuasiNewtonMethod_hessian, A.B_zero,hB]
  · intro A hx hB hA
    exact hdfp.superlinear (A.toHessianIteration hA) hx hB

/-- The original, strictly active BFGS trajectory needs no separate seed hypothesis.
Positive definiteness follows from the run at iteration zero. -/
theorem bfgsMethod_superlinear_of_fullStepHessianBFGSOn
    (D : Set Point) (f : Point → ℝ)
    (h : HasQuasiNewtonStrongLocalMinimizerAssumptions D f)
    (h_oneThird : dfpOneThirdConditionInNeighborhood h) :
    ∃ ε > 0, ∃ δ > 0, ∀ A : GeneralQuasiNewtonMethod f,
      A.IsFullStepHessianBFGSOn D →
      ‖A.x0 - h.xStar‖ < ε →
      dfpMatrixNorm (dfpReferenceHessian h) (A.hessian 0 - dfpReferenceHessian h) < δ →
      HasSuperlinearConvergenceTo A h.xStar := by
  obtain ⟨ε,hε,δ,hδ,hstart⟩ :=
    bfgsMethod_tendsto_and_superlinear_of_small_initial_errors D f h h_oneThird
  refine ⟨ε,hε,δ,hδ,?_⟩
  intro A hA hx hB
  exact (hstart _ _ hx hB (hA.hessian_posDef 0)).2 A rfl rfl hA.untilStationary

end Chapter05Theorem5421
