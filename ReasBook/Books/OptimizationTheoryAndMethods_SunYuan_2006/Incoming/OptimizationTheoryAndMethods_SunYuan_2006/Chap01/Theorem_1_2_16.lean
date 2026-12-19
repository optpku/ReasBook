/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import ReasLib.LinearAlgebra.Matrix.Woodbury

universe u

open scoped Matrix

namespace Matrix

-- Semantic recall: `Matrix.add_mul_mul_inv_eq_sub` specializes to the formula below
-- with `C = 1` and `V = Vᴴ`.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Theorem_1_2_16.lean -/
/-- Chapter01 Theorem 1.2.16 (1): if `A` is nonsingular and
`1 + Vᴴ * A⁻¹ * U` is invertible, then `A + U * Vᴴ` is invertible. -/
theorem isUnit_add_mul_conjTranspose
    {n m : ℕ} {α : Type u} [CommRing α] [Star α]
    (A : Matrix (Fin n) (Fin n) α)
    (U V : Matrix (Fin n) (Fin m) α)
    (hA : IsUnit A) (hSchur : IsUnit (1 + Vᴴ * A⁻¹ * U)) :
    IsUnit (A + U * Vᴴ) :=
  (Matrix.isUnit_add_mul_iff_isUnit_one_add_mul A U Vᴴ hA).mpr hSchur

/-- Chapter01 Theorem 1.2.16 (2): under the same hypotheses,
`(A + U * Vᴴ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᴴ * A⁻¹ * U)⁻¹ * Vᴴ * A⁻¹`. -/
theorem inv_add_mul_conjTranspose
    {n m : ℕ} {α : Type u} [CommRing α] [Star α]
    (A : Matrix (Fin n) (Fin n) α)
    (U V : Matrix (Fin n) (Fin m) α)
    (hA : IsUnit A) (hSchur : IsUnit (1 + Vᴴ * A⁻¹ * U)) :
    (A + U * Vᴴ)⁻¹ = A⁻¹ - A⁻¹ * U * (1 + Vᴴ * A⁻¹ * U)⁻¹ * Vᴴ * A⁻¹ := by
  have hSchur' : IsUnit ((1 : Matrix (Fin m) (Fin m) α)⁻¹ + Vᴴ * A⁻¹ * U) := by
    simpa only [inv_one] using hSchur
  simpa only [inv_one, Matrix.mul_one] using
    Matrix.add_mul_mul_inv_eq_sub A U (1 : Matrix (Fin m) (Fin m) α) Vᴴ
    hA isUnit_one hSchur'

end Matrix
