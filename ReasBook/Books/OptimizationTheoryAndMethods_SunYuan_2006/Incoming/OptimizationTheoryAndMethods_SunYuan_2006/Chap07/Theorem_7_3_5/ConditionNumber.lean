/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Matrix.ConditionNumber
public import ReasLib.Analysis.Matrix.RegularizedGram

#check (_root_.Matrix.largestHermitianEigenvalue :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.IsHermitian → 0 < n → ℝ)

#check (_root_.Matrix.largestHermitianEigenvalue_eq :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n),
    Matrix.largestHermitianEigenvalue hA hn = hA.eigenvalues₀ ⟨0, by simpa using hn⟩)

#check (_root_.Matrix.smallestHermitianEigenvalue :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.IsHermitian → 0 < n → ℝ)

#check (_root_.Matrix.smallestHermitianEigenvalue_eq :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n),
    Matrix.smallestHermitianEigenvalue hA hn =
      hA.eigenvalues₀ ⟨n - 1, by simpa using Nat.sub_lt hn (Nat.succ_pos 0)⟩)

#check (_root_.Matrix.hermitianSpectralConditionNumber :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.IsHermitian → 0 < n → ℝ)

#check (_root_.Matrix.hermitianSpectralConditionNumber_eq :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hn : 0 < n),
    Matrix.hermitianSpectralConditionNumber hA hn =
      Matrix.largestHermitianEigenvalue hA hn / Matrix.smallestHermitianEigenvalue hA hn)

#check (_root_.Matrix.posDefSpectralConditionNumber :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → 0 < n → ℝ)

#check (_root_.Matrix.posDefSpectralConditionNumber_eq :
  ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.PosDef) (hn : 0 < n),
    Matrix.posDefSpectralConditionNumber hA hn = Matrix.hermitianSpectralConditionNumber hA.1 hn)

/-
In the Levenberg–Marquardt family `J(x)ᵀ * J(x) + μ • D(x)`, `D(x)` is a
positive-definite diagonal damping matrix and `μ` ranges over `Set.Ioi 0`.
-/
#check (_root_.Matrix.regularizedNormalConditionNumber :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → ∀ D : Matrix (Fin n) (Fin n) ℝ,
    Matrix.IsPositiveDefiniteDiagonalMatrix D → 0 < n → Set.Ioi (0 : ℝ) → ℝ)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_5/ConditionNumber.lean
The Levenberg–Marquardt specialization takes `D(x) = diag (diag (J(x)ᵀ * J(x)))`
and assumes positive definiteness throughout the positive damping domain.
-/
#check (_root_.Matrix.diagonallyRegularizedNormalConditionNumber :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ),
    (∀ μ : Set.Ioi (0 : ℝ), (Matrix.diagonallyRegularizedNormal J μ.1).PosDef) →
    0 < n → Set.Ioi (0 : ℝ) → ℝ)
