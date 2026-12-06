/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_5_1
public import Mathlib.LinearAlgebra.Matrix.SemiringInverse

/-!
# One-sided inverses over an arbitrary commutative ring (Exercise 14.5.2)

Shoup, §14.3, after Exercise 14.6: part (b) of Exercise 14.5.1 — a square matrix with a single
left or right inverse is invertible — remains true over an arbitrary commutative ring, not just
a field. Shoup notes that the proof requires determinant theory. Mathlib's determinant/adjugate
development supplies the needed Dedekind finiteness of the matrix monoid as the low-priority
instance `IsStablyFiniteRing R` for commutative semirings, so no extra hypothesis is needed.
-/

public section

open Matrix

universe u v

namespace Ch14

variable {R : Type u} [CommRing R] {n : Type v} [Fintype n] [DecidableEq n]

/-- Exercise 14.5.2. Over an arbitrary commutative ring `R`, a square matrix `A : R^{n×n}` that
has either a left inverse or a right inverse is invertible: there is some matrix `B` with
`B * A = 1` and `A * B = 1`. This extends part (b) of Exercise 14.5.1 beyond fields; the proof
uses determinant theory. -/
theorem isInvertibleMatrix_of_leftInverse_or_rightInverse {A : Matrix n n R}
    (h : (∃ B, IsLeftInverse B A) ∨ (∃ C, IsRightInverse C A)) : IsInvertibleMatrix A := sorry

/-- Companion bridge to mathlib's canonical unit owner: over an arbitrary commutative ring, a
square matrix `A` with either a left inverse or a right inverse is a unit of the matrix monoid
(`IsUnit A`). -/
theorem isUnit_of_leftInverse_or_rightInverse_of_commRing {A : Matrix n n R}
    (h : (∃ B, IsLeftInverse B A) ∨ (∃ C, IsRightInverse C A)) : IsUnit A := sorry

end Ch14

end
