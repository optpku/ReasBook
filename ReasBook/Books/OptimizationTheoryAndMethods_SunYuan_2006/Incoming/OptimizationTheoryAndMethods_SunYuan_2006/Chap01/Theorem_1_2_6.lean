/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import ReasLib.Analysis.Matrix.NeumannSeries

-- Semantic recall: this perturbation result reuses the chapter's source-facing
-- matrix norm owners from Definition 1.2.2 rather than introducing a second
-- local norm hierarchy.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_6.lean
If `N` is a submultiplicative matrix norm on `Matrix (Fin n) (Fin n) ℝ` with `N 1 = 1`,
if `A` is invertible with `N A⁻¹ ≤ α`, if `N (A - B) ≤ β`, and if `α * β < 1`,
then `B` is invertible and `N B⁻¹ ≤ α / (1 - α * β)`.
-/
#check (@_root_.Matrix.isUnit_and_matrixNorm_inv_le_of_sub_le :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
      IsMatrixNorm N → MatrixNormSubmultiplicative N → N 1 = 1 →
      ∀ {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ},
        IsUnit A → N A⁻¹ ≤ α → N (A - B) ≤ β → α * β < 1 →
        IsUnit B ∧ N B⁻¹ ≤ α / (1 - α * β))

#check (@_root_.Matrix.isUnit_of_matrixNorm_sub_le :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
      IsMatrixNorm N → MatrixNormSubmultiplicative N → N 1 = 1 →
      ∀ {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ},
        IsUnit A → N A⁻¹ ≤ α → N (A - B) ≤ β → α * β < 1 → IsUnit B)

#check (@_root_.Matrix.matrixNorm_inv_le_of_sub_le :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
      IsMatrixNorm N → MatrixNormSubmultiplicative N → N 1 = 1 →
      ∀ {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ},
        IsUnit A → N A⁻¹ ≤ α → N (A - B) ≤ β → α * β < 1 →
        N B⁻¹ ≤ α / (1 - α * β))

#check (@_root_.Matrix.matrixNorm_sub_rev_le :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
      IsMatrixNorm N → ∀ {A B : Matrix (Fin n) (Fin n) ℝ} {β : ℝ},
        N (A - B) ≤ β → N (B - A) ≤ β)

#check (@_root_.Matrix.matrixNorm_inv_mul_sub_lt_one_of_bounds :
    ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
      IsMatrixNorm N → MatrixNormSubmultiplicative N →
      ∀ {A B : Matrix (Fin n) (Fin n) ℝ} {α β : ℝ},
        N A⁻¹ ≤ α → N (A - B) ≤ β → α * β < 1 → N (A⁻¹ * (B - A)) < 1)
