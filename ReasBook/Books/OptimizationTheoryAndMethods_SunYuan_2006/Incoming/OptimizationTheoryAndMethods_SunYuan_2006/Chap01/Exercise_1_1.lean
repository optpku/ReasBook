/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_2
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import ReasLib.Analysis.Matrix.InverseBound

open Matrix

-- This exercise reuses the chapter's matrix-norm owners from `Definition_1_2_2` rather than
-- duplicating local norm wrappers.

/- The companion estimate applies to any matrix bound consistent with the vector norm.
The lower bound is zero if the bound on the inverse is zero. -/
#check (_root_.Matrix.div_inv_bound_le_mulVec :
  ∀ {n : ℕ} (v : (Fin n → ℝ) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (_hv : IsVectorNorm v) (_hCons : MatrixNormConsistent v v N)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : IsUnit A) (x : Fin n → ℝ),
    v x / N A⁻¹ ≤ v (A *ᵥ x))

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_1.lean
Chapter 1, Exercise 1.1 specializes the consistency-only estimate to a compatible matrix norm. -/
#check (_root_.Matrix.div_inv_norm_le_mulVec :
  ∀ {n : ℕ} (v : (Fin n → ℝ) → ℝ) (N : Matrix (Fin n) (Fin n) ℝ → ℝ)
    (_hv : IsVectorNorm v) (_hNorm : IsMatrixNorm N) (_hCons : MatrixNormConsistent v v N)
    (A : Matrix (Fin n) (Fin n) ℝ) (_hA : IsUnit A) (x : Fin n → ℝ),
    v x / N A⁻¹ ≤ v (A *ᵥ x))
