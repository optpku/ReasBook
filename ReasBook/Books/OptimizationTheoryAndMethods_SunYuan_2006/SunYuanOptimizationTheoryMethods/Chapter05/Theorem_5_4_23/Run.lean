/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter02.Definition_2_5_extra_3
import SunYuanOptimizationTheoryMethods.Chapter02.Lemma_2_5_6
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_28
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_14
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_19.HessianBounds
import SunYuanOptimizationTheoryMethods.Chapter01.Theorem_1_3_17
import SunYuanOptimizationTheoryMethods.Chapter03.Algorithm_3_6_extra_2
import SunYuanOptimizationTheoryMethods.Chapter03.Definition_3_5_1
import SunYuanOptimizationTheoryMethods.Chapter03.Lemma_3_6_3
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_2_2.ConvergenceRates
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_4_1
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_2
import SunYuanOptimizationTheoryMethods.Chapter03.Theorem_3_6_6
import SunYuanOptimizationTheoryMethods.Chapter05.Algorithm_5_1_1
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_1_extra_3
import SunYuanOptimizationTheoryMethods.Chapter05.Definition_5_2_extra_1
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_2_2
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Ambient
import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_23.Update
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Convex.Extrema
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable section

open Filter
open Asymptotics
open scoped Matrix.Norms.L2Operator
open RestrictedBroydenAmbient

section Chapter05Theorem5423

variable {n : ℕ}

/-- A restricted-Broyden run on `D` for `f` consists of iterates `x k`, Hessian approximations
`B k`, explicit gradients `g k`, search directions `d k`, step sizes `α k`, a fixed
Broyden-class parameter `θ ∈ (0, 1)`, and the Hessian-side Broyden update together with the
secant positivity conditions used throughout the local convergence analysis. -/
structure RestrictedBroydenRun
    (D : Set (Point n)) (f : Point n → ℝ) where
  B0 : MatrixN n
  x : ℕ → Point n
  B : ℕ → MatrixN n
  g : ℕ → Point n
  d : ℕ → Point n
  α : ℕ → ℝ
  θ : ℝ
  iterates_mem : ∀ k : ℕ, x k ∈ D
  B_zero : B 0 = B0
  hasGradientAt : ∀ k : ℕ, HasGradientAt f (g k) (x k)
  direction_eq : ∀ k : ℕ, d k = -Matrix.toEuclideanLin ((B k)⁻¹) (g k)
  stepSize_pos : ∀ k : ℕ, 0 < α k
  update : ∀ k : ℕ, x (k + 1) = x k + α k • d k
  theta_mem : θ ∈ Set.Ioo (0 : ℝ) 1
  secant_curvature_pos :
    ∀ k : ℕ, 0 < dotProduct (x (k + 1) - x k) (g (k + 1) - g k)
  step_quadratic_pos :
    ∀ k : ℕ,
      0 < dotProduct
        (x (k + 1) - x k) (Matrix.toEuclideanLin (B k) (x (k + 1) - x k))
  broyden_update :
    ∀ k : ℕ,
      B (k + 1) =
        restrictedBroydenHessianUpdate (B k) (x (k + 1) - x k) (g (k + 1) - g k) θ

/-- Source-semantic expansion of `RestrictedBroydenRun D f`. This exposes the iterates,
gradient model, fixed restricted-Broyden parameter condition `θ ∈ (0, 1)`, and the secant and
update data bundled into the run object. -/
theorem RestrictedBroydenRun.spec
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) :
    (∀ k : ℕ, A.x k ∈ D) ∧
      A.B 0 = A.B0 ∧
      (∀ k : ℕ, HasGradientAt f (A.g k) (A.x k)) ∧
      (∀ k : ℕ, A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) ∧
      (∀ k : ℕ, 0 < A.α k) ∧
      (∀ k : ℕ, A.x (k + 1) = A.x k + A.α k • A.d k) ∧
      A.θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ, 0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k)) ∧
      (∀ k : ℕ,
        0 < dotProduct
          (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k))) ∧
      ∀ k : ℕ,
        A.B (k + 1) =
          restrictedBroydenHessianUpdate
            (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) A.θ := by
  exact ⟨A.iterates_mem, A.B_zero, A.hasGradientAt, A.direction_eq, A.stepSize_pos, A.update,
    A.theta_mem, A.secant_curvature_pos, A.step_quadratic_pos, A.broyden_update⟩

/-- A restricted-Broyden run can be used as its iterate sequence `x`. -/
instance instCoeFunRestrictedBroydenRun
    {D : Set (Point n)} {f : Point n → ℝ} :
    CoeFun (RestrictedBroydenRun D f) (fun _ ↦ ℕ → Point n) where
  coe A := A.x

namespace RestrictedBroydenRun

@[simp] theorem coe_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The inverse-form quasi-Newton view of a restricted-Broyden run with zero stopping tolerance.
The concrete iterate, gradient, direction, and step-size data are unchanged; only the
operator-valued inverse approximation `H k = Matrix.toEuclideanLin ((A.B k)⁻¹)` is exposed
through the canonical Chapter 5 owner `GeneralQuasiNewtonMethod` once the Hessian
approximations are known to stay positive definite. -/
theorem hessian_quasiNewtonEquation
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (k : ℕ) :
    satisfiesQuasiNewtonEquationHessianForm
      (Matrix.toEuclideanLin (A.B (k + 1)))
      (A.x (k + 1) - A.x k)
      (A.g (k + 1) - A.g k) := by
  let s : Point n := A.x (k + 1) - A.x k
  let y : Point n := A.g (k + 1) - A.g k
  have hsy : dotProduct s y ≠ 0 := ne_of_gt (A.secant_curvature_pos k)
  have hsBs_pos : 0 < dotProduct s (Matrix.toEuclideanLin (A.B k) s) := by
    simpa [s] using A.step_quadratic_pos k
  rw [satisfiesQuasiNewtonEquationHessianForm_toEuclideanLin_iff]
  -- Route correction: rewrite the local update to the explicit restricted-Broyden update and
  -- reuse its dedicated secant-equation interface.
  rw [A.broyden_update k]
  simpa [s, y] using
    restrictedBroydenHessianUpdate_mulVec (A.B k) s y A.θ hsy (ne_of_gt hsBs_pos)

/-- Helper for Chapter05 Theorem 5.4.23: a positive-definite restricted-Broyden stage converts
the Hessian-form secant equation to the inverse-form one. -/
theorem quasiNewtonEquation_of_posDef
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (k : ℕ)
    (hPos : (A.B (k + 1)).PosDef) :
    satisfiesQuasiNewtonEquation
      (Matrix.toEuclideanLin ((A.B (k + 1))⁻¹))
      (A.g (k + 1) - A.g k)
      (A.x (k + 1) - A.x k) := by
  let _ := hPos.isUnit.invertible
  have hMul :
      Matrix.toEuclideanLin ((A.B (k + 1))⁻¹) *
          Matrix.toEuclideanLin (A.B (k + 1)) =
        1 := by
    ext x i
    simp [Matrix.mulVec_mulVec, Matrix.inv_mul_of_invertible, Matrix.one_mulVec]
  -- Positive definiteness supplies invertibility, so the canonical inverse conversion applies.
  exact satisfiesQuasiNewtonEquation_of_mul_eq_one hMul (A.hessian_quasiNewtonEquation k)

/-- The inverse-form quasi-Newton view of a restricted-Broyden run with zero stopping tolerance.
The concrete iterate, gradient, direction, and step-size data are unchanged; only the
operator-valued inverse approximation `H k = Matrix.toEuclideanLin ((A.B k)⁻¹)` is exposed
through the canonical Chapter 5 owner `GeneralQuasiNewtonMethod`. -/
abbrev toGeneralQuasiNewtonMethod
    {D : Set (Point n)} {f : Point n → ℝ} (A : RestrictedBroydenRun D f)
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) :
    GeneralQuasiNewtonMethod f :=
  { ε := 0
    x := A.x
    H := fun k ↦ Matrix.toEuclideanLin ((A.B k)⁻¹)
    g := A.g
    d := A.d
    α := A.α
    epsilon_nonneg := le_rfl
    hasGradientAt := A.hasGradientAt
    direction_eq := fun k _ ↦ by
      simpa using A.direction_eq k
    stepSize_pos := fun k _ ↦ A.stepSize_pos k
    update := fun k _ ↦ by
      simpa using A.update k
    stationaryContinuation := fun k hk ↦ by
      have hg_norm : ‖A.g k‖ = 0 := le_antisymm hk (norm_nonneg _)
      have hg : A.g k = 0 := norm_eq_zero.mp hg_norm
      -- Once the recorded gradient vanishes, the frozen-tail convention keeps the iterate fixed.
      calc
        A.x (k + 1) = A.x k + A.α k • A.d k := A.update k
        _ = A.x k + A.α k • (-Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) := by
          rw [A.direction_eq k]
        _ = A.x k := by simp [hg]
    quasiNewtonEquation := fun _ _ ↦ by
      simpa using A.quasiNewtonEquation_of_posDef _ (hB_posDef _) }

@[simp] theorem toGeneralQuasiNewtonMethod_coe_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) (k : ℕ) :
    A.toGeneralQuasiNewtonMethod hB_posDef k = A k :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_g
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) (k : ℕ) :
    (A.toGeneralQuasiNewtonMethod hB_posDef).g k = A.g k :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_d
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) (k : ℕ) :
    (A.toGeneralQuasiNewtonMethod hB_posDef).d k = A.d k :=
  rfl

@[simp] theorem toGeneralQuasiNewtonMethod_α
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (hB_posDef : ∀ k : ℕ, (A.B k).PosDef) (k : ℕ) :
    (A.toGeneralQuasiNewtonMethod hB_posDef).α k = A.α k :=
  rfl

/-- Exact line search on the canonical inverse-form bridge
`A.toGeneralQuasiNewtonMethod` gives the same stagewise minimization statement for the
source-facing restricted-Broyden run `A`. -/
theorem exactLineSearch_isMinOn
    {D : Set (Point n)} {f : Point n → ℝ} {A : RestrictedBroydenRun D f}
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (hA : (A.toGeneralQuasiNewtonMethod hB_posDef).HasExactLineSearchOnNonnegativeRay) (k : ℕ) :
    IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) := by
  change IsMinOn (fun a : ℝ ↦ f (A k + a • A.d k)) (Set.Ici 0) (A.α k)
  simpa using hA.isMinOn k

/-- Every stage of a restricted-Broyden run with exact line search on the canonical
inverse-form bridge carries the line-search minimization property together with the standard
restricted-Broyden step data. -/
theorem exactLineSearch_stepSpec
    {D : Set (Point n)} {f : Point n → ℝ} {A : RestrictedBroydenRun D f}
    (hB_posDef : ∀ k : ℕ, (A.B k).PosDef)
    (hA : (A.toGeneralQuasiNewtonMethod hB_posDef).HasExactLineSearchOnNonnegativeRay)
    (k : ℕ) :
    IsMinOn (LineSearch.profile f (A k) (A.d k)) (Set.Ici 0) (A.α k) ∧
      A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ∧
      0 < dotProduct
        (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) ∧
      A.B (k + 1) =
        restrictedBroydenHessianUpdate
          (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) A.θ := by
  exact ⟨exactLineSearch_isMinOn hB_posDef hA k, A.direction_eq k, A.stepSize_pos k, A.update k,
    A.theta_mem, A.secant_curvature_pos k, A.step_quadratic_pos k, A.broyden_update k⟩

/-- Every restricted-Broyden stage carries the search-direction, step-update, fixed
restricted-Broyden parameter, secant positivity, and Broyden-update data recorded in
`RestrictedBroydenRun D f`. -/
theorem stepSpec
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenRun D f) (k : ℕ) :
    A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ∧
      0 < dotProduct
        (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) ∧
      A.B (k + 1) =
        restrictedBroydenHessianUpdate
          (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) A.θ := by
  exact ⟨A.direction_eq k, A.stepSize_pos k, A.update k, A.theta_mem, A.secant_curvature_pos k,
    A.step_quadratic_pos k, A.broyden_update k⟩

end RestrictedBroydenRun

/-- A restricted-Broyden method on `D` for `f` is a restricted-Broyden run equipped with
Wolfe-Powell parameters and the corresponding line-search inequalities at every stage. -/
structure RestrictedBroydenMethod
    (D : Set (Point n)) (f : Point n → ℝ)
    extends RestrictedBroydenRun D f where
  rho : ℝ
  sigma : ℝ
  wolfeParameters : WolfePowellParameters rho sigma
  armijo :
    ∀ k : ℕ,
      f (x (k + 1)) ≤ f (x k) + rho * α k * dotProduct (g k) (d k)
  curvature :
    ∀ k : ℕ,
      sigma * dotProduct (g k) (d k) ≤ dotProduct (g (k + 1)) (d k)

/-- Source-semantic expansion of `RestrictedBroydenMethod D f`. This exposes the iterates,
gradient model, fixed restricted-Broyden parameter condition `θ ∈ (0, 1)`, and the
Wolfe-Powell parameter owner bundled into the run object. -/
theorem RestrictedBroydenMethod.spec
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) :
    (∀ k : ℕ, A.x k ∈ D) ∧
      A.B 0 = A.B0 ∧
      (∀ k : ℕ, HasGradientAt f (A.g k) (A.x k)) ∧
      (∀ k : ℕ, A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k)) ∧
      (∀ k : ℕ, 0 < A.α k) ∧
      (∀ k : ℕ, A.x (k + 1) = A.x k + A.α k • A.d k) ∧
      A.θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      (∀ k : ℕ, 0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k)) ∧
      (∀ k : ℕ,
        0 < dotProduct
          (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k))) ∧
      (∀ k : ℕ,
        A.B (k + 1) =
          restrictedBroydenHessianUpdate
            (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) A.θ) ∧
      WolfePowellParameters A.rho A.sigma ∧
      (∀ k : ℕ,
        f (A.x (k + 1)) ≤ f (A.x k) + A.rho * A.α k * dotProduct (A.g k) (A.d k)) ∧
      ∀ k : ℕ,
        A.sigma * dotProduct (A.g k) (A.d k) ≤ dotProduct (A.g (k + 1)) (A.d k) := by
  exact ⟨A.toRestrictedBroydenRun.iterates_mem, A.toRestrictedBroydenRun.B_zero,
    A.toRestrictedBroydenRun.hasGradientAt, A.toRestrictedBroydenRun.direction_eq,
    A.toRestrictedBroydenRun.stepSize_pos, A.toRestrictedBroydenRun.update,
    A.toRestrictedBroydenRun.theta_mem, A.toRestrictedBroydenRun.secant_curvature_pos,
    A.toRestrictedBroydenRun.step_quadratic_pos, A.toRestrictedBroydenRun.broyden_update,
    A.wolfeParameters, A.armijo, A.curvature⟩

/-- A restricted-Broyden method can be viewed as its underlying restricted-Broyden run. -/
instance instCoeRestrictedBroydenMethodRestrictedBroydenRun
    {D : Set (Point n)} {f : Point n → ℝ} :
    Coe (RestrictedBroydenMethod D f) (RestrictedBroydenRun D f) where
  coe A := A.toRestrictedBroydenRun

/-- The Wolfe-Powell parameter owner carried by a restricted-Broyden method is available to
typeclass search. -/
instance instWolfePowellParametersRestrictedBroydenMethod
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) :
    WolfePowellParameters A.rho A.sigma :=
  A.wolfeParameters

/-- A restricted-Broyden method can be used as its iterate sequence `x`. -/
instance instCoeFunRestrictedBroydenMethod
    {D : Set (Point n)} {f : Point n → ℝ} :
    CoeFun (RestrictedBroydenMethod D f) (fun _ ↦ ℕ → Point n) where
  coe A := A.x

namespace RestrictedBroydenMethod

@[simp] theorem coe_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    A k = A.x k :=
  rfl

/-- The shifted tail `k ↦ A (N + k)` of a restricted-Broyden method is again a
restricted-Broyden method with the same Wolfe-Powell and update data. -/
def natShift
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N : ℕ) :
    RestrictedBroydenMethod D f :=
  { B0 := A.B N
    x := fun k ↦ A (N + k)
    B := fun k ↦ A.B (N + k)
    g := fun k ↦ A.g (N + k)
    d := fun k ↦ A.d (N + k)
    α := fun k ↦ A.α (N + k)
    θ := A.θ
    iterates_mem := fun k ↦ A.iterates_mem (N + k)
    B_zero := by simp
    hasGradientAt := fun k ↦ A.hasGradientAt (N + k)
    direction_eq := fun k ↦ A.direction_eq (N + k)
    stepSize_pos := fun k ↦ A.stepSize_pos (N + k)
    update := fun k ↦ by simpa [Nat.add_assoc] using A.update (N + k)
    theta_mem := A.theta_mem
    secant_curvature_pos := fun k ↦ by
      simpa [Nat.add_assoc] using A.secant_curvature_pos (N + k)
    step_quadratic_pos := fun k ↦ by
      simpa [Nat.add_assoc] using A.step_quadratic_pos (N + k)
    broyden_update := fun k ↦ by
      simpa [Nat.add_assoc] using A.broyden_update (N + k)
    rho := A.rho
    sigma := A.sigma
    wolfeParameters := A.wolfeParameters
    armijo := fun k ↦ by
      simpa [Nat.add_assoc] using A.armijo (N + k)
    curvature := fun k ↦ by
      simpa [Nat.add_assoc] using A.curvature (N + k) }

@[simp] theorem natShift_apply
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N k : ℕ) :
    A.natShift N k = A (N + k) :=
  rfl

@[simp] theorem natShift_B
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N k : ℕ) :
    (A.natShift N).B k = A.B (N + k) :=
  rfl

@[simp] theorem natShift_g
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N k : ℕ) :
    (A.natShift N).g k = A.g (N + k) :=
  rfl

@[simp] theorem natShift_d
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N k : ℕ) :
    (A.natShift N).d k = A.d (N + k) :=
  rfl

@[simp] theorem natShift_α
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (N k : ℕ) :
    (A.natShift N).α k = A.α (N + k) :=
  rfl

/-- Every restricted-Broyden stage carries the search-direction, step-update, fixed
restricted-Broyden parameter, curvature, Broyden-update, and Wolfe-Powell data recorded in
`RestrictedBroydenMethod D f`. -/
theorem stepSpec
    {D : Set (Point n)} {f : Point n → ℝ}
    (A : RestrictedBroydenMethod D f) (k : ℕ) :
    A.d k = -Matrix.toEuclideanLin ((A.B k)⁻¹) (A.g k) ∧
      0 < A.α k ∧
      A.x (k + 1) = A.x k + A.α k • A.d k ∧
      A.θ ∈ Set.Ioo (0 : ℝ) 1 ∧
      0 < dotProduct (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) ∧
      0 < dotProduct
        (A.x (k + 1) - A.x k) (Matrix.toEuclideanLin (A.B k) (A.x (k + 1) - A.x k)) ∧
      A.B (k + 1) =
        restrictedBroydenHessianUpdate
          (A.B k) (A.x (k + 1) - A.x k) (A.g (k + 1) - A.g k) A.θ ∧
      WolfePowellParameters A.rho A.sigma ∧
      f (A.x (k + 1)) ≤ f (A.x k) + A.rho * A.α k * dotProduct (A.g k) (A.d k) ∧
      A.sigma * dotProduct (A.g k) (A.d k) ≤ dotProduct (A.g (k + 1)) (A.d k) := by
  exact ⟨A.toRestrictedBroydenRun.direction_eq k, A.toRestrictedBroydenRun.stepSize_pos k,
    A.toRestrictedBroydenRun.update k, A.toRestrictedBroydenRun.theta_mem,
    A.toRestrictedBroydenRun.secant_curvature_pos k,
    A.toRestrictedBroydenRun.step_quadratic_pos k, A.toRestrictedBroydenRun.broyden_update k,
    inferInstance, A.armijo k, A.curvature k⟩

end RestrictedBroydenMethod

end Chapter05Theorem5423
