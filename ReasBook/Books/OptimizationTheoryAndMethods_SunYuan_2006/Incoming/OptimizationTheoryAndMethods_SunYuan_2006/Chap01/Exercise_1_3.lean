/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.InnerProductSpace.PiL2
import ReasLib.LinearAlgebra.Matrix.PosDef.CauchySchwarz

open Matrix

-- Mathlib's `abs_real_inner_le_norm` gives Euclidean Cauchy-Schwarz.
-- The squared estimate for the matrix variant comes from
-- `LinearMap.BilinForm.apply_sq_le_of_symm` through the squared matrix inequality.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_3.lean
Chapter01 Exercise 1.3 (1): the Euclidean Cauchy-Schwarz inequality on `ℝ^n` is the
mathlib theorem `abs_real_inner_le_norm` specialized to Euclidean vectors.
-/
#check (_root_.abs_real_inner_le_norm :
  ∀ {n : ℕ} (x y : EuclideanSpace ℝ (Fin n)), |inner ℝ x y| ≤ ‖x‖ * ‖y‖)

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_3.lean
Chapter01 Exercise 1.3 (2): if `A` is a real symmetric positive-definite matrix, then
`|xᵀ A y| ≤ sqrt (xᵀ A x) * sqrt (yᵀ A y)`, written on `EuclideanSpace ℝ (Fin n)` as a
`dotProduct`/`Matrix.mulVec` inequality. The original `posDefMatrixCauchySchwarz` statement is
`Matrix.PosDef.abs_dotProduct_mulVec_le`.
-/
#check (_root_.Matrix.PosDef.abs_dotProduct_mulVec_le :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (_ : A.PosDef)
    (x y : EuclideanSpace ℝ (Fin n)),
    |dotProduct x (A.mulVec y)| ≤
      Real.sqrt (dotProduct x (A.mulVec x)) * Real.sqrt (dotProduct y (A.mulVec y)))
