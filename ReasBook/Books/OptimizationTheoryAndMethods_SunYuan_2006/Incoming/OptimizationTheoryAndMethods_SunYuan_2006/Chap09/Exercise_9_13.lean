/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib.LinearAlgebra.Matrix.Rank
import SunYuanOptimizationTheoryMethods.Chapter09.Theorem_9_3_2
import ReasLib.Optimization.EqualityConstrained.QuadraticKKT

open Matrix

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap09/Exercise_9_13.lean
Chapter 9, Exercise 9.13. If `A` has full row rank and the columns of `Z` span its kernel,
then the block matrix `[[B, Aᵀ], [A, 0]]` is nonsingular exactly when `Zᵀ B Z` is nonsingular.
The rectangular full-column-rank implication used for the coordinate maps is the reverse
direction of `Matrix.mulVec_injective_iff_rank_eq_card` specialized to finite column indices.
-/
#check (_root_.kktMatrix_isUnit_iff_isUnit_reducedHessian :
  ∀ {𝕜 : Type _} [Field 𝕜] {m n : ℕ}
    (B : Matrix (Fin n) (Fin n) 𝕜) (A : Matrix (Fin m) (Fin n) 𝕜)
    (Z : Matrix (Fin n) (Fin (n - m)) 𝕜),
    Matrix.rank A = m → IsReducedNullMatrix Aᵀ Z →
      (IsUnit (kktMatrix B (-Aᵀ)) ↔ IsUnit (Zᵀ * B * Z)))
