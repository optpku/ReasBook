/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.ThirdOrderTensor

open scoped BigOperators

-- Semantic recall: `lean_leansearch` surfaced abstract tensor-product contraction APIs, but
-- this item is a coordinate definition on `ℝ^n`, and nearby Chapter 6 files use the explicit
-- `EuclideanSpace ℝ (Fin n)` / matrix surface for finite-dimensional data.

/- The original description calls the norm the ℓ² norm of the coordinate array.
The defining equation uses ℓ² across the sup norms of the horizontal faces. -/

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Definition_6_3_1.lean
Chapter06 Definition 6.3.1 represents a third-order tensor on ℝⁿ by its coordinate array. -/
#check (_root_.ThirdOrderTensor : ℕ → Type)

#check (_root_.ThirdOrderTensor.horizontalFace :
  {n : ℕ} → ThirdOrderTensor n → Fin n → Matrix (Fin n) (Fin n) ℝ)

#check (_root_.ThirdOrderTensor.horizontalFace_apply :
  ∀ {n : ℕ} (T : ThirdOrderTensor n) (i j k : Fin n),
    T.horizontalFace i j k = T i j k)

#check (_root_.ThirdOrderTensor.mulVecVec :
  {n : ℕ} → ThirdOrderTensor n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n))

#check (_root_.ThirdOrderTensor.mulVecVec_apply :
  ∀ {n : ℕ} (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    T.mulVecVec v w i = dotProduct v ((T.horizontalFace i).mulVec w))

#check (_root_.ThirdOrderTensor.mulVecVec_apply_eq_sum :
  ∀ {n : ℕ} (T : ThirdOrderTensor n) (v w : EuclideanSpace ℝ (Fin n)) (i : Fin n),
    T.mulVecVec v w i = ∑ j : Fin n, ∑ k : Fin n, T i j k * v j * w k)

#check (_root_.ThirdOrderTensor.frobeniusNorm : {n : ℕ} → ThirdOrderTensor n → ℝ)

#check (_root_.ThirdOrderTensor.frobeniusNorm_eq :
  ∀ {n : ℕ} (T : ThirdOrderTensor n), T.frobeniusNorm = ‖WithLp.toLp 2 T‖)
