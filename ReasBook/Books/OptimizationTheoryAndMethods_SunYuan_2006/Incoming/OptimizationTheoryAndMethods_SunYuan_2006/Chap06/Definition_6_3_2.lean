/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_3_1
import Mathlib.Data.Matrix.Mul
import ReasLib.LinearAlgebra.ThirdOrderTensor

-- Semantic recall: `lean_leansearch` surfaced `Matrix.vecMulVec` and
-- `Matrix.rank_vecMulVec_le` as the canonical rank-one matrix API. This file keeps the source's
-- third-order tensor as the concrete owner from Definition 6.3.1 and expresses its horizontal
-- faces through `Matrix.vecMulVec`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Definition_6_3_2.lean
Chapter06 Definition 6.3.2 (1): the third-order rank-one tensor `u ⊗ v ⊗ w` is the tensor
with entries `T i j k = u i * v j * w k`.
Chapter06 Definition 6.3.2 (2): its `i`-th horizontal face is the rank-one matrix construction
`u i • Matrix.vecMulVec v w`.
-/
#check (_root_.ThirdOrderTensor.rankOne :
  ∀ {n : ℕ}, (u v w : EuclideanSpace ℝ (Fin n)) → ThirdOrderTensor n)

#check (_root_.ThirdOrderTensor.rankOne_apply :
  ∀ {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) (i j k : Fin n),
    ThirdOrderTensor.rankOne u v w i j k = u i * v j * w k)

#check (_root_.ThirdOrderTensor.horizontalFace_rankOne_apply :
  ∀ {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) (i j k : Fin n),
    ((ThirdOrderTensor.rankOne u v w).horizontalFace i) j k = u i * v j * w k)

#check (_root_.ThirdOrderTensor.horizontalFace_rankOne :
  ∀ {n : ℕ} (u v w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    (ThirdOrderTensor.rankOne u v w).horizontalFace i = u i • Matrix.vecMulVec v w)
