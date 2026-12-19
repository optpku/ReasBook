/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_12
import ReasLib.LinearAlgebra.Matrix.DiagonalDominance.Nonsingular

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_13.lean
Chapter01 Theorem 1.2.13 (Diagonal Dominant Theorem). A real square matrix is invertible
if it is strictly diagonally dominant or irreducibly diagonally dominant. The latter uses
the predicate from Definition 1.2.12, and the strict case follows from the Gershgorin
determinant criterion. Matrix invertibility is expressed by `IsUnit A`. -/
#check (_root_.Matrix.isUnit_of_strict_or_irreduciblyDiagonallyDominant :
  ∀ {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ),
    A.IsStrictlyDiagonallyDominant ∨ A.IsIrreduciblyDiagonallyDominant → IsUnit A)
