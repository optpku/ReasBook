/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import ReasLib.Analysis.Matrix.NeumannSeries

open scoped BigOperators

-- Semantic recall: these statements reuse the chapter's source-facing matrix
-- norm owners from Definition 1.2.2. The proof works by wrapping matrices so
-- the abstract norm `N` becomes the ambient norm and then transporting the
-- resulting geometric-series identities back to ordinary matrices.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_5.lean
Chapter01 Theorem 1.2.5. For a normalized submultiplicative matrix norm, the Neumann series
gives invertibility, the inverse formula, and the inverse-norm bound for `1 - E` when
`N E < 1`. For a nonsingular `A`, it gives the corresponding three conclusions for a
perturbation `B` when `N (A⁻¹ * (B - A)) < 1`.
-/
#check (@_root_.Matrix.neumannSeries_and_perturbation :
  ∀ {n : ℕ} {N : Matrix (Fin n) (Fin n) ℝ → ℝ},
    IsMatrixNorm N → MatrixNormSubmultiplicative N → N 1 = 1 →
    ((∀ E : Matrix (Fin n) (Fin n) ℝ, N E < 1 →
      IsUnit (1 - E) ∧
        (1 - E)⁻¹ = (∑' k : ℕ, E ^ k) ∧
        N ((1 - E)⁻¹) ≤ 1 / (1 - N E)) ∧
    (∀ A B : Matrix (Fin n) (Fin n) ℝ, IsUnit A → N (A⁻¹ * (B - A)) < 1 →
      IsUnit B ∧
        B⁻¹ = (∑' k : ℕ, (1 - A⁻¹ * B) ^ k * A⁻¹) ∧
        N B⁻¹ ≤ N A⁻¹ / (1 - N (A⁻¹ * (B - A))))))
