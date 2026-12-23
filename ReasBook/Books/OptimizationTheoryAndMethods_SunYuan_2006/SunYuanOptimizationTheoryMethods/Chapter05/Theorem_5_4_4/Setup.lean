/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter05.Theorem_5_4_4.Assumptions
import Mathlib.Analysis.CStarAlgebra.Matrix

noncomputable section

open scoped Matrix.Norms.L2Operator

section Chapter05Theorem544Setup

variable {n : ℕ}

/-- The Euclidean matrix model for Chapter 5 quasi-Newton operator approximations. -/
abbrev QuasiNewtonMatrix (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- A scaled quasi-Newton run on `D` records the Jacobian approximations `B k`, chosen inverses
`BInv k`, step sizes `α k`, iterate sequence `x`, the inverse identities for `B k`, and the
source update `x (k + 1) = x k - α k • BInv k (F (x k))`. -/
structure ScaledQuasiNewtonSetup
    (F : QuasiNewtonPoint n → QuasiNewtonPoint n) (D : Set (QuasiNewtonPoint n)) where
  B : ℕ → QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n
  BInv : ℕ → QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n
  α : ℕ → ℝ
  x : ℕ → QuasiNewtonPoint n
  leftInverse : ∀ k : ℕ, Function.LeftInverse (BInv k) (B k)
  rightInverse : ∀ k : ℕ, Function.RightInverse (BInv k) (B k)
  update : ∀ k : ℕ, x (k + 1) = x k - α k • BInv k (F (x k))
  iterates_mem : ∀ k : ℕ, x k ∈ D

namespace ScaledQuasiNewtonSetup

/-- The Euclidean matrix-model representative of the operator approximation `A.B k`. This is a
thin source-facing bridge from the scaled quasi-Newton owner to the Chapter 5 matrix surface. -/
abbrev matrix
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n} {D : Set (QuasiNewtonPoint n)}
    (A : ScaledQuasiNewtonSetup F D) (k : ℕ) : QuasiNewtonMatrix n :=
  (Matrix.toEuclideanCLM :
    QuasiNewtonMatrix n ≃⋆ₐ[ℝ] QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n).symm (A.B k)

/-- Passing `A.matrix k` through `Matrix.toEuclideanCLM` recovers the intrinsic operator
approximation `A.B k`. -/
@[simp] theorem matrix_toEuclideanCLM
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n} {D : Set (QuasiNewtonPoint n)}
    (A : ScaledQuasiNewtonSetup F D) (k : ℕ) :
    (Matrix.toEuclideanCLM :
      QuasiNewtonMatrix n ≃⋆ₐ[ℝ] QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n) (A.matrix k) =
      A.B k := by
  simp [ScaledQuasiNewtonSetup.matrix]

/-- Passing `A.matrix k` through `Matrix.toEuclideanLin` recovers the intrinsic operator
approximation `A.B k` on the underlying linear-map surface. -/
@[simp] theorem matrix_toEuclideanLin
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n} {D : Set (QuasiNewtonPoint n)}
    (A : ScaledQuasiNewtonSetup F D) (k : ℕ) :
    (A.matrix k).toEuclideanLin = A.B k := by
  rw [← Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact congrArg
    (fun T : QuasiNewtonPoint n →L[ℝ] QuasiNewtonPoint n ↦
      (T : QuasiNewtonPoint n →ₗ[ℝ] QuasiNewtonPoint n))
    (A.matrix_toEuclideanCLM k)

/-- Source-semantic expansion of `ScaledQuasiNewtonSetup F D`. -/
theorem spec
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n} {D : Set (QuasiNewtonPoint n)}
    (A : ScaledQuasiNewtonSetup F D) :
    (∀ k : ℕ, Function.LeftInverse (A.BInv k) (A.B k)) ∧
      (∀ k : ℕ, Function.RightInverse (A.BInv k) (A.B k)) ∧
      (∀ k : ℕ, A.x (k + 1) = A.x k - A.α k • A.BInv k (F (A.x k))) ∧
      ∀ k : ℕ, A.x k ∈ D := by
  exact ⟨A.leftInverse, A.rightInverse, A.update, A.iterates_mem⟩

/-- Each `A.B k` in a scaled quasi-Newton run is invertible with inverse `A.BInv k`. -/
theorem B_isInvertible
    {F : QuasiNewtonPoint n → QuasiNewtonPoint n} {D : Set (QuasiNewtonPoint n)}
    (A : ScaledQuasiNewtonSetup F D) (k : ℕ) :
    (A.B k).IsInvertible := by
  exact ContinuousLinearMap.IsInvertible.of_inverse
    (show A.B k ∘L A.BInv k = ContinuousLinearMap.id ℝ (QuasiNewtonPoint n) by
      ext x i
      simpa using congrArg (fun y : QuasiNewtonPoint n ↦ y i) (A.rightInverse k x))
    (show A.BInv k ∘L A.B k = ContinuousLinearMap.id ℝ (QuasiNewtonPoint n) by
      ext x i
      simpa using congrArg (fun y : QuasiNewtonPoint n ↦ y i) (A.leftInverse k x))

end ScaledQuasiNewtonSetup

end Chapter05Theorem544Setup
