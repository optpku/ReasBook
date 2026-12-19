/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.QuasiNewton.Sparse

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap05/Theorem_5_6_1.lean
The row-restricted vectors `s(i)` from (5.6.14) form the sparse-pattern matrix.
The sparse quasi-Newton matrix `Q` in (5.6.27) is its Hadamard product with
its transpose plus the diagonal of squared row lengths. The quadratic form
has the sum-of-squares expansion (5.6.29).
-/
#check (_root_.Matrix.sparseQuasiNewton_posDef :
  ∀ {n : ℕ} (J : Set (Fin n × Fin n)) (s : EuclideanSpace ℝ (Fin n)),
    (Matrix.sparseQuasiNewton J s).det ≠ 0 → (Matrix.sparseQuasiNewton J s).PosDef)
