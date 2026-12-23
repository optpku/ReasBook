/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import Mathlib
import ReasLib.LinearAlgebra.Matrix.ModifiedCholesky

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Algorithm_3_3_2.lean
Chapter03 Algorithm 3.3.2. The Gill-Murray recursion factors the corrected
matrix in the cumulative pivot order.
-/
#check (_root_.ModifiedCholeskyFactorization.factorization :
  ∀ {n : ℕ} (A : ModifiedCholeskyFactorization n),
    A.permutedCorrectedMatrix = modifiedCholeskySystemMatrix A.L A.d)

/-
Chapter03 Algorithm 3.3.2 (2)

The modified Cholesky factorization needs about `(1 / 6) n^3` arithmetic operations,
almost the same as the normal Cholesky factorization.
-/
