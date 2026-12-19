/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Definition_6_3_1
import Mathlib.Data.Matrix.Mul
import ReasLib.LinearAlgebra.ThirdOrderTensor

section

variable {n : ℕ}

local notation "Point" => EuclideanSpace ℝ (Fin n)

-- Semantic recall: `lean_leansearch` surfaced `Matrix.vecMulVec` and
-- `Matrix.rank_vecMulVec_le` as the canonical rank-one matrix API. This file keeps the source's
-- third-order tensor as the concrete owner from Definition 6.3.1 and expresses its horizontal
-- faces through `Matrix.vecMulVec`.

namespace ThirdOrderTensor

#check @_root_.ThirdOrderTensor.rankOne


open scoped ThirdOrderTensor

#check @_root_.ThirdOrderTensor.rankOne_apply

#check @_root_.ThirdOrderTensor.horizontalFace_rankOne_apply

#check @_root_.ThirdOrderTensor.horizontalFace_rankOne

end ThirdOrderTensor

end
