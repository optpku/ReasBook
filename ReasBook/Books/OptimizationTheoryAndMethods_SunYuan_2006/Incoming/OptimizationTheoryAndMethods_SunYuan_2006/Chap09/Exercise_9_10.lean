/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.Rank
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_10.lean
The KKT matrix (9.3.47) is nonsingular when `A` has full column rank, `Z` is a
reduced-null-space matrix for `A`, and the reduced Hessian `Zᵀ G Z` is positive definite.
-/
#check (_root_.kktMatrix_isUnit_of_rank_eq_of_reducedHessian_posDef :
  ∀ {n m k : ℕ} (G : Matrix (Fin n) (Fin n) ℝ) (A : Matrix (Fin n) (Fin m) ℝ)
    (Z : Matrix (Fin n) (Fin k) ℝ),
    Matrix.rank A = m → IsReducedNullMatrix A Z →
    (Z.transpose * G * Z).PosDef → IsUnit (kktMatrix G A))
