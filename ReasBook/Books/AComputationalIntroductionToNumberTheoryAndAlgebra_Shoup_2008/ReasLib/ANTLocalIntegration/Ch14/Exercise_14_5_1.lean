/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# Left and right inverses of a square matrix (Exercise 14.5.1)

Shoup, §14.3, Exercise 14.6. For a square matrix `A` over a ring `R`, a matrix `B` is a
*left inverse* of `A` when `B * A = 1`, and a matrix `C` is a *right inverse* of `A` when
`A * C = 1`.

The one-sided predicates `Ch14.IsLeftInverse` and `Ch14.IsRightInverse` sit beside the
two-sided `Ch14.IsMatrixInverse` of Definition 14.5.1. The exercise's parts are recorded
below: a left inverse and a right inverse of the same matrix coincide, so the one-sided
notions give a genuine inverse, and over a field a single one-sided inverse already forces
invertibility. The canonical mathlib owners are `IsUnit` (existence of a two-sided inverse)
and the unit bridges of `Mathlib.LinearAlgebra.Matrix.SemiringInverse`.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- Exercise 14.5.1. For square matrices `B, A : R^{n×n}`, `B` is a *left inverse* of `A` when
`B * A = 1`, where `1` is the `n × n` identity matrix. -/
def IsLeftInverse (B A : Matrix n n R) : Prop := B * A = 1

/-- Exercise 14.5.1. For square matrices `C, A : R^{n×n}`, `C` is a *right inverse* of `A` when
`A * C = 1`, where `1` is the `n × n` identity matrix. -/
def IsRightInverse (C A : Matrix n n R) : Prop := A * C = 1

/-- The defining condition of `IsLeftInverse B A`: `B * A = 1`. -/
theorem isLeftInverse_iff {B A : Matrix n n R} : IsLeftInverse B A ↔ B * A = 1 := sorry

/-- The defining condition of `IsRightInverse C A`: `A * C = 1`. -/
theorem isRightInverse_iff {C A : Matrix n n R} : IsRightInverse C A ↔ A * C = 1 := sorry

/-- Companion bridge: a left inverse `B` of `A` (`B * A = 1`) makes `A` a unit of the matrix
monoid, via mathlib's `Matrix.isUnit_of_left_inverse`. -/
theorem isUnit_of_isLeftInverse {B A : Matrix n n R} (h : IsLeftInverse B A) : IsUnit A := sorry

/-- Companion bridge: a right inverse `C` of `A` (`A * C = 1`) makes `A` a unit of the matrix
monoid, via mathlib's `Matrix.isUnit_of_right_inverse`. -/
theorem isUnit_of_isRightInverse {C A : Matrix n n R} (h : IsRightInverse C A) : IsUnit A := sorry

/-- Exercise 14.5.1 (1). If `B` is a left inverse of `A` and `C` is a right inverse of `A`
(`B * A = 1` and `A * C = 1`), then `B = C`, via
`B = B * I = B * (A * C) = (B * A) * C = I * C = C`. Hence `B` is also a right inverse of `A`,
and both are two-sided inverses of `A`. -/
theorem leftInverse_eq_rightInverse {A B C : Matrix n n R} (hL : IsLeftInverse B A)
    (hR : IsRightInverse C A) : B = C := sorry

/-- Exercise 14.5.1 (1). A left inverse and a right inverse of `A` coincide, and the common
matrix is a two-sided inverse of `A` in the sense of Definition 14.5.1. -/
theorem isMatrixInverse_of_leftInverse_of_rightInverse {A B C : Matrix n n R}
    (hL : IsLeftInverse B A) (hR : IsRightInverse C A) : IsMatrixInverse B A := sorry

/-- Exercise 14.5.1 (2). Over a field, a square matrix `A` that has either a left inverse or a
right inverse is invertible: some matrix `B` satisfies `B * A = 1` and `A * B = 1`. -/
theorem isInvertible_of_leftInverse_or_rightInverse {k : Type u} [Field k] {κ : Type v}
    [Fintype κ] [DecidableEq κ] {A : Matrix κ κ k}
    (h : (∃ B, IsLeftInverse B A) ∨ (∃ C, IsRightInverse C A)) : IsInvertibleMatrix A := sorry

/-- Companion bridge to mathlib's canonical unit owner: over a field, a square matrix `A` that
has either a left inverse or a right inverse is a unit of the matrix monoid (`IsUnit A`). This
restates the conclusion of Exercise 14.5.1 (2) in unit language. -/
theorem isUnit_of_leftInverse_or_rightInverse {k : Type u} [Field k] {κ : Type v}
    [Fintype κ] [DecidableEq κ] {A : Matrix κ κ k}
    (h : (∃ B, IsLeftInverse B A) ∨ (∃ C, IsRightInverse C A)) : IsUnit A := sorry

/-- Companion bridge: invertibility from a one-sided inverse for an arbitrary commutative ring
`R` equipped with Dedekind finiteness of the matrix monoid (`IsStablyFiniteRing R`). This is the
source's closing note that the field hypothesis of Exercise 14.5.1 (2) is not essential. -/
theorem stablyFinite_isInvertible_of_leftInverse_or_rightInverse [IsStablyFiniteRing R]
    {A : Matrix n n R} (h : (∃ B, IsLeftInverse B A) ∨ (∃ C, IsRightInverse C A)) :
    IsInvertibleMatrix A := sorry

end Ch14
