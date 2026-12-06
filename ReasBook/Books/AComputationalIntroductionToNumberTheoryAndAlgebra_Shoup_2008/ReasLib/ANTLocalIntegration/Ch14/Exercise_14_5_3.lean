/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse
public import Mathlib.Algebra.Group.Units.Defs

/-!
# Invertibility of the factors of an invertible product (Exercise 14.5.3)

Shoup, §14.3, Exercise 14.7. If `A` and `B` are square matrices over a field `K` and the
product `A * B` is invertible, then both `A` and `B` are invertible. The book's two-sided
invertibility predicate is `Ch14.IsInvertibleMatrix` (Definition 14.5.1); its canonical
interpretation is `IsUnit` in the matrix monoid, via `Ch14.isInvertibleMatrix_iff_isUnit`,
and the monoid-level statement is `IsUnit.mul_iff`. Over a field, `IsStablyFiniteRing K`
holds, so the matrix monoid is Dedekind finite.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {K : Type u} [Field K] {n : Type v} [Fintype n] [DecidableEq n]

/-- Exercise 14.5.3. If `A` and `B` are square matrices over a field `K` and the product `A * B`
has a two-sided inverse (`IsInvertibleMatrix (A * B)`, Definition 14.5.1), then both `A` and `B`
have two-sided inverses: `IsInvertibleMatrix A ∧ IsInvertibleMatrix B`. -/
theorem isInvertible_of_mul {A B : Matrix n n K}
    (h : IsInvertibleMatrix (A * B)) : IsInvertibleMatrix A ∧ IsInvertibleMatrix B := sorry

/-- Companion to `isInvertible_of_mul`: the left factor `A` of an invertible product `A * B` is
invertible (`IsInvertibleMatrix A`). -/
theorem isInvertible_left_of_mul {A B : Matrix n n K}
    (h : IsInvertibleMatrix (A * B)) : IsInvertibleMatrix A := sorry

/-- Companion to `isInvertible_of_mul`: the right factor `B` of an invertible product `A * B` is
invertible (`IsInvertibleMatrix B`). -/
theorem isInvertible_right_of_mul {A B : Matrix n n K}
    (h : IsInvertibleMatrix (A * B)) : IsInvertibleMatrix B := sorry

/-- Companion to `isInvertible_of_mul`: over a field, the product `A * B` of square matrices is
invertible if and only if both factors are, matching `IsUnit.mul_iff`
(`IsUnit (A * B) ↔ IsUnit A ∧ IsUnit B`). -/
theorem isInvertible_mul_iff (A B : Matrix n n K) :
    IsInvertibleMatrix (A * B) ↔ IsInvertibleMatrix A ∧ IsInvertibleMatrix B := sorry

end Ch14
