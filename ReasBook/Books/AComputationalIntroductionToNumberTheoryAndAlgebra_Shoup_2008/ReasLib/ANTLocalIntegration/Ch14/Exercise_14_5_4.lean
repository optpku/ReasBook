/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_5_3
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.Group.Units.Defs

/-!
# The inverse of a matrix (Exercise 14.5.4)

The sourced item is Shoup, §14.3, Exercise 14.7 (this entry carries the label
`Exercise 14.5.4`): for square matrices `A` and `B` over a field whose product `A * B` is
invertible, both `A` and `B` are themselves invertible, using the book's two-sided
invertibility predicate `Ch14.IsInvertibleMatrix` from Definition 14.5.1.

The mathematics is already owned by `Ch14.isInvertible_of_mul` (Exercise 14.5.3), whose
canonical form is `IsUnit.mul_iff` for the Dedekind-finite monoid of square matrices. This
file only records the source-facing statement as a thin bridge, with no separate owner.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {K : Type u} [Field K] {n : Type v} [Fintype n] [DecidableEq n]

/-- Exercise 14.5.4. If `A` and `B` are square matrices over a field and their product `A * B` is
invertible, then both `A` and `B` are invertible. The sourced item is Shoup Exercise 14.7; this
is the same claim already stated as `Ch14.isInvertible_of_mul`. -/
theorem isInvertible_factors_exercise_14_5_4 {A B : Matrix n n K}
    (h : IsInvertibleMatrix (A * B)) :
    IsInvertibleMatrix A ∧ IsInvertibleMatrix B := sorry

end Ch14
