/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

module

public import Mathlib
public import ReasLib.Analysis.Matrix.RegularizedGram

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap07/Theorem_7_3_5/MatrixFamily.lean
In (7.3.27), the real Jacobian `J` has `m` residual rows and `n` variable columns.
The regularized normal matrix `Jᵀ * J + μ • D` and the damping matrix `D` are
square and indexed by `Fin n`. The Levenberg–Marquardt specialization takes
`D = diag (diag (Jᵀ * J))`.
-/
#check (_root_.Matrix.regularizedNormal_posDef :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
    Matrix.IsPositiveDefiniteDiagonalMatrix D → ∀ {μ : ℝ}, 0 < μ →
      (Matrix.regularizedNormal J D μ).PosDef)

#check (_root_.Matrix.regularizedNormal_isHermitian :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ),
    Matrix.IsPositiveDefiniteDiagonalMatrix D → ∀ μ : Set.Ioi (0 : ℝ),
      (Matrix.regularizedNormal J D μ.1).IsHermitian)

#check (_root_.Matrix.regularizedNormal :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ →
    ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.gramDiagonal :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.diagonallyRegularizedNormal :
  ∀ {m n : ℕ}, Matrix (Fin m) (Fin n) ℝ → ℝ → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.Matrix.regularizedNormal_eq :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) (μ : ℝ),
    Matrix.regularizedNormal J D μ = Jᵀ * J + μ • D)

#check (_root_.Matrix.gramDiagonal_eq :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ),
    Matrix.gramDiagonal J = Matrix.diagonal (fun i : Fin n ↦ (Jᵀ * J) i i))

#check (_root_.Matrix.gramDiagonal_apply_diag :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (i : Fin n),
    Matrix.gramDiagonal J i i = (Jᵀ * J) i i)

#check (_root_.Matrix.gramDiagonal_apply_offDiag :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) {i j : Fin n},
    i ≠ j → Matrix.gramDiagonal J i j = 0)

#check (_root_.Matrix.diagonallyRegularizedNormal_eq :
  ∀ {m n : ℕ} (J : Matrix (Fin m) (Fin n) ℝ) (μ : ℝ),
    Matrix.diagonallyRegularizedNormal J μ = Jᵀ * J + μ • Matrix.gramDiagonal J)

#check (_root_.Matrix.IsPositiveDefiniteDiagonalMatrix :
  ∀ {n : ℕ}, Matrix (Fin n) (Fin n) ℝ → Prop)

#check (_root_.Matrix.IsPositiveDefiniteDiagonalMatrix.isHermitian :
  ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ},
    Matrix.IsPositiveDefiniteDiagonalMatrix M → M.IsHermitian)

#check (_root_.Matrix.IsPositiveDefiniteDiagonalMatrix.posDef :
  ∀ {n : ℕ} {M : Matrix (Fin n) (Fin n) ℝ},
    Matrix.IsPositiveDefiniteDiagonalMatrix M → M.PosDef)
