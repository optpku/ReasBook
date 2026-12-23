/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.Woodbury

universe u v

open scoped Matrix

-- Semantic recall: `Matrix.add_mul_mul_inv_eq_sub` is the Woodbury identity in mathlib.
-- This item keeps the source-facing vector form and derives it from that owner theorem.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_15.lean
Chapter01 Theorem 1.2.15 (1): if `A` is nonsingular and
`1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0`, then the rank-one update `A + Matrix.vecMulVec u v`
is nonsingular. -/
#check (_root_.Matrix.isUnit_add_vecMulVec :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {α : Type v} [Field α]
    (A : Matrix n n α) (u v : n → α),
    IsUnit A → 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 → IsUnit (A + Matrix.vecMulVec u v))

/- Chapter01 Theorem 1.2.15 (2): under the same hypotheses,
`(A + Matrix.vecMulVec u v)⁻¹ = A⁻¹ -
  (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹)`. -/
#check (_root_.Matrix.inv_add_vecMulVec :
  ∀ {n : Type u} [Fintype n] [DecidableEq n] {α : Type v} [Field α]
    (A : Matrix n n α) (u v : n → α),
    IsUnit A → 1 + v ⬝ᵥ (A⁻¹ *ᵥ u) ≠ 0 →
      (A + Matrix.vecMulVec u v)⁻¹ =
        A⁻¹ - (1 + v ⬝ᵥ (A⁻¹ *ᵥ u))⁻¹ • Matrix.vecMulVec (A⁻¹ *ᵥ u) (v ᵥ* A⁻¹))
