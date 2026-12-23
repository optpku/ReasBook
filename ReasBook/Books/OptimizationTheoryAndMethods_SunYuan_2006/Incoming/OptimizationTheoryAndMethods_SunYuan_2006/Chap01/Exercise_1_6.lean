/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.LinearAlgebra.Matrix.Woodbury

universe u v w

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Exercise_1_6.lean
Chapter01 Exercise 1.6 (1): the Sherman-Morrison formula `(1.2.67)` as the
`m = Fin 1`, `C = 1` specialization of the Woodbury identity. -/
#check (_root_.Matrix.shermanMorrison :
    ∀ {n : Type u} [Fintype n] [DecidableEq n] {α : Type v} [CommRing α]
    (A : Matrix n n α) (U : Matrix n (Fin 1) α) (V : Matrix (Fin 1) n α),
    IsUnit A →
    IsUnit ((1 : Matrix (Fin 1) (Fin 1) α) + V * A⁻¹ * U) →
    (A + U * V)⁻¹ =
      A⁻¹ - A⁻¹ * U * ((1 : Matrix (Fin 1) (Fin 1) α) + V * A⁻¹ * U)⁻¹ * V * A⁻¹)

/- Chapter01 Exercise 1.6 (2): the Sherman-Morrison-Woodbury formula `(1.2.68)` is exactly the
canonical Woodbury identity already provided by `Matrix.add_mul_mul_inv_eq_sub`. -/
#check (_root_.Matrix.add_mul_mul_inv_eq_sub :
    ∀ {m : Type w} {n : Type u} {α : Type v}
    [Fintype n] [DecidableEq n] [CommRing α] [Fintype m] [DecidableEq m]
    (A : Matrix n n α) (U : Matrix n m α) (C : Matrix m m α) (V : Matrix m n α),
    IsUnit A → IsUnit C → IsUnit (C⁻¹ + V * A⁻¹ * U) →
    (A + U * C * V)⁻¹ = A⁻¹ - A⁻¹ * U * (C⁻¹ + V * A⁻¹ * U)⁻¹ * V * A⁻¹)
