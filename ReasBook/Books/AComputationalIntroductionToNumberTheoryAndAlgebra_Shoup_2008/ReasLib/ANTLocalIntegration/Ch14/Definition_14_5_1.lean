/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Algebra.Group.Invertible.Basic
public import Mathlib.LinearAlgebra.Matrix.Invertible

/-!
# The inverse of a matrix (Definition 14.5.1)

Shoup, §14.3 "The inverse of a matrix". Over a commutative ring `R`, for a square matrix
`A : R^{n×n}` (`n` a finite decidable index type), a matrix `B` is an inverse of `A` when
`B * A = A * B = 1`; such an inverse is unique; it is denoted `A⁻¹`; `A` is invertible
(non-singular) if it has an inverse; and `(A⁻¹)⁻¹ = A`.

The source-facing predicates `Ch14.IsMatrixInverse` and `Ch14.IsInvertibleMatrix` record the
book's definitions. The canonical mathlib owners are the data class `Invertible A` for a chosen
inverse (`⅟A`, with `⅟A * A = 1` and `A * ⅟A = 1`) and `IsUnit A` for the proposition that an
inverse exists. Mathlib already uses `A⁻¹` for the total determinant–adjugate inverse
`Matrix.inv`, so the chosen inverse of a square matrix is written `⅟A` here.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- Definition 14.5.1. For a square matrix `A : R^{n×n}`, a matrix `B` is an inverse of `A` when
`B * A = 1` and `A * B = 1`, where `1` is the `n × n` identity matrix. -/
def IsMatrixInverse (B A : Matrix n n R) : Prop := B * A = 1 ∧ A * B = 1

/-- Definition 14.5.1. A square matrix `A : R^{n×n}` is invertible, or non-singular, when it has
an inverse `B`, i.e. `B * A = 1` and `A * B = 1`. -/
def IsInvertibleMatrix (A : Matrix n n R) : Prop := ∃ B, IsMatrixInverse B A

/-- Definition 14.5.1. The defining condition of `IsMatrixInverse B A`: `B * A = 1` and
`A * B = 1`. -/
theorem isMatrixInverse_iff {B A : Matrix n n R} :
    IsMatrixInverse B A ↔ B * A = 1 ∧ A * B = 1 := sorry

/-- Definition 14.5.1. The defining condition of `IsInvertibleMatrix A`: there is a matrix `B`
with `B * A = 1` and `A * B = 1`. -/
theorem isInvertibleMatrix_iff {A : Matrix n n R} :
    IsInvertibleMatrix A ↔ ∃ B, B * A = 1 ∧ A * B = 1 := sorry

/-- Definition 14.5.1. Uniqueness of an inverse: if `B` and `C` are both inverses of `A`
(`B * A = 1 = A * B` and `C * A = 1 = A * C`), then `B = C`, via the chain
`B = B * I = B * (A * C) = (B * A) * C = I * C = C`. -/
theorem isMatrixInverse_unique {B C A : Matrix n n R} (hB : IsMatrixInverse B A)
    (hC : IsMatrixInverse C A) : B = C := sorry

/-- Definition 14.5.1. The chain used for uniqueness: a left inverse of `A` and a right inverse
of `A` coincide (`B = B * I = B * (A * C) = (B * A) * C = I * C = C`). One-sided hypotheses
alone do not suffice over a general commutative ring. -/
theorem leftInv_eq_of_rightInv {A B C : Matrix n n R} (hBA : B * A = 1)
    (hAC : A * C = 1) : B = C := sorry

/-- Definition 14.5.1. If `B` is an inverse of `A` and `A` has a chosen inverse `⅟A`, then
`B` is that chosen inverse: `⅟A = B`. -/
theorem invOf_eq_of_isMatrixInverse {A B : Matrix n n R} [Invertible A]
    (h : IsMatrixInverse B A) : ⅟A = B := sorry

/-- Definition 14.5.1. The chosen inverse `⅟A` of an invertible matrix is an inverse of `A` in
the sense of `IsMatrixInverse`. -/
theorem invOf_isMatrixInverse {A : Matrix n n R} [Invertible A] :
    IsMatrixInverse (⅟A) A := sorry

/-- Definition 14.5.1. A matrix is the inverse of its chosen inverse: `⅟(⅟A) = A`. -/
theorem invOf_invOf {A : Matrix n n R} [Invertible A] [Invertible (⅟A)] :
    ⅟(⅟A) = A := sorry

/-- Definition 14.5.1. A square matrix has an inverse exactly when it is a unit of the matrix
monoid, i.e. mathlib's `IsUnit A`. Dedekind finiteness of the matrix monoid (provided by
`IsStablyFiniteRing R`) is needed to pass from a two-sided inverse to a unit. -/
theorem isInvertibleMatrix_iff_isUnit [IsStablyFiniteRing R] {A : Matrix n n R} :
    IsInvertibleMatrix A ↔ IsUnit A := sorry

/-- Definition 14.5.1. A square matrix is singular, i.e. not invertible, exactly when it is not
a unit of the matrix monoid, under Dedekind finiteness of the matrix monoid. -/
theorem not_isInvertibleMatrix_iff [IsStablyFiniteRing R] {A : Matrix n n R} :
    ¬IsInvertibleMatrix A ↔ ¬IsUnit A := sorry

end Ch14
