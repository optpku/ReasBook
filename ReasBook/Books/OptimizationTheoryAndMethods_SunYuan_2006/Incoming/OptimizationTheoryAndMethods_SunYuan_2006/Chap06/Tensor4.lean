/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.InnerProductSpace.FourthOrderTensor

open scoped BigOperators Tensor4

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Tensor4.lean -/
#check (_root_.Tensor4.isSymmetric_iff_adjacent_transpositions :
  ∀ {n : ℕ} (V : Tensor4 n), V.IsSymmetric ↔
    (∀ i j k l, V i j k l = V j i k l) ∧
      (∀ i j k l, V i j k l = V i k j l) ∧
        ∀ i j k l, V i j k l = V i j l k)

#check (_root_.Tensor4 : ℕ → Type)

#check (_root_.Tensor4.Flattened : ℕ → Type)

#check (_root_.Tensor4.rankOne :
  ∀ {n : ℕ}, EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Tensor4 n)

#check (_root_.Tensor4.rankOne_apply :
  ∀ {n : ℕ} (u v w x : EuclideanSpace ℝ (Fin n)) (i j k l : Fin n),
    (⟪u, v, w, x⟫₄) i j k l = u i * v j * w k * x l)

#check (_root_.Tensor4.apply :
  ∀ {n : ℕ}, Tensor4 n → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)

#check (_root_.Tensor4.apply_eq :
  ∀ {n : ℕ} (V : Tensor4 n) (u v w x : EuclideanSpace ℝ (Fin n)),
    V.apply u v w x = ∑ i, ∑ j, ∑ k, ∑ l, V i j k l * u i * v j * w k * x l)

#check (_root_.Tensor4.apply_rankOne :
  ∀ {n : ℕ} (u v w x a b c d : EuclideanSpace ℝ (Fin n)),
    (⟪u, v, w, x⟫₄).apply a b c d =
      inner ℝ u a * inner ℝ v b * inner ℝ w c * inner ℝ x d)

#check (_root_.Tensor4.flatten : ∀ {n : ℕ}, Tensor4 n → Tensor4.Flattened n)

#check (_root_.Tensor4.flatten_apply :
  ∀ {n : ℕ} (V : Tensor4 n) (i j k l : Fin n),
    ((((V.flatten).ofLp i).ofLp j).ofLp k).ofLp l = V i j k l)

#check (_root_.Tensor4.frobeniusNorm : ∀ {n : ℕ}, Tensor4 n → ℝ)

/- The source name `Tensor4.frobeniusNorm_eq` maps to the same norm unfolding theorem. -/
#check (_root_.Tensor4.frobeniusNorm_eq_flatten_norm :
  ∀ {n : ℕ} (V : Tensor4 n), V.frobeniusNorm = ‖V.flatten‖)

#check (_root_.Tensor4.IsSymmetric : ∀ {n : ℕ}, Tensor4 n → Prop)
