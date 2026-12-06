/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import Mathlib.Algebra.Group.Invertible.Basic

/-!
# Notation 14.5.1: inverses of products and powers

Shoup, §14.3 "The inverse of a matrix". For invertible square matrices `A` and `B`,
`A * B` is invertible with inverse `⅟B * ⅟A`; and for every `k : ℕ`, `A ^ k` is
invertible with inverse `⅟A ^ k`. The latter expresses the source's `(A⁻¹) ^ k`,
written `A ^ (-k)` there for non-negative `k`, using the existing natural power.

The chosen inverse `⅟A` is Mathlib's `Invertible` data, not the total
determinant–adjugate inverse `Matrix.inv`.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- The product of two invertible square matrices is invertible, with chosen inverse
`⅟B * ⅟A`. -/
instance invertibleMatrixMul (A B : Matrix n n R) [Invertible A] [Invertible B] :
    Invertible (A * B) :=
  invertibleMul A B

/-- Notation 14.5.1. If `A` and `B` are invertible `n × n` matrices, then
`(A * B)⁻¹ = B⁻¹ * A⁻¹`, for the chosen inverses: `⅟B * ⅟A` is an inverse of `A * B`. -/
theorem isMatrixInverse_invOf_mul (A B : Matrix n n R) [Invertible A] [Invertible B] :
    IsMatrixInverse (⅟B * ⅟A) (A * B) := sorry

/-- Notation 14.5.1. The product of two invertible `n × n` matrices is invertible. -/
theorem isInvertibleMatrix_mul (A B : Matrix n n R) [Invertible A] [Invertible B] :
    IsInvertibleMatrix (A * B) := sorry

/-- Notation 14.5.1. If `A` is an invertible `n × n` matrix and `k` is a non-negative integer,
then `A ^ k` is invertible with inverse `(A⁻¹) ^ k`, here `⅟A ^ k`. -/
theorem isMatrixInverse_invOf_pow (A : Matrix n n R) [Invertible A] (k : ℕ) :
    IsMatrixInverse (⅟A ^ k) (A ^ k) := sorry

/-- Notation 14.5.1. For every non-negative integer `k`, the power `A ^ k` of an invertible
`n × n` matrix `A` is invertible. -/
theorem isInvertibleMatrix_pow (A : Matrix n n R) [Invertible A] (k : ℕ) :
    IsInvertibleMatrix (A ^ k) := sorry

end Ch14
