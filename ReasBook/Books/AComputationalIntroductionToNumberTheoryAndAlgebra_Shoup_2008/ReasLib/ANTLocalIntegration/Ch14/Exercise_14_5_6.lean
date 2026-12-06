/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_4_3_Vandermonde
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_5_1
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Singularity of the Vandermonde matrix (Exercise 14.5.6)

Shoup's Exercise 14.10, with the notation of Example 14.2. For points `x : Fin k → R`, the
Vandermonde matrix `Matrix.vandermonde x` with `(i, j)`-entry `x i ^ j` is invertible exactly when
every difference `x i - x j` with `i ≠ j` is a unit of `R`.

The canonical owner of invertibility is `IsUnit`; the source-facing predicate is the book's
`Ch14.IsInvertibleMatrix`. The displayed column convention of Example 14.2 is recovered through
`Matrix.multiPointEval_toMatrix`, since the source matrix is the transpose of
`Matrix.vandermonde x`.
-/

public section

open Matrix

universe u

namespace Ch14

section CommRing

variable {R : Type u} [CommRing R] {k : ℕ}

/-- The Vandermonde matrix `Matrix.vandermonde x` is a unit of the matrix monoid exactly when all
pairwise differences `x i - x j`, `i ≠ j`, are units of `R`. -/
theorem isUnit_vandermonde_iff (x : Fin k → R) :
    IsUnit (Matrix.vandermonde x) ↔ ∀ i j : Fin k, i ≠ j → IsUnit (x i - x j) := sorry

/-- The multi-point evaluation matrix of a ring depends invertibly on the Vandermonde matrix: the
source matrix `Matrix.transpose (Matrix.vandermonde x)` is a unit exactly when all pairwise
differences of the evaluation points are units. -/
theorem multiPointEval_isUnit_iff (x : Fin k → R) :
    IsUnit (Matrix.transpose (Matrix.vandermonde x)) ↔
      ∀ i j : Fin k, i ≠ j → IsUnit (x i - x j) := sorry

end CommRing

/-- Exercise 14.5.6 (1) (Shoup Exercise 14.10). With the notation of Example 14.2, the Vandermonde
matrix `Matrix.vandermonde x` is invertible, in the sense of Definition 14.5.1, if and only if
`x i - x j ∈ Rˣ` for all `i ≠ j`. -/
theorem isInvertibleMatrix_vandermonde_iff {K : Type u} [Field K] {k : ℕ} (x : Fin k → K) :
    IsInvertibleMatrix (Matrix.vandermonde x) ↔ ∀ i j : Fin k, i ≠ j → IsUnit (x i - x j) :=
  sorry

/-- Exercise 14.5.6 (2) (Shoup Exercise 14.10). The Vandermonde matrix `Matrix.vandermonde x` of
points in a field is singular if and only if some pair of distinct points has a difference which
is not a unit. -/
theorem not_isInvertibleMatrix_vandermonde_iff {K : Type u} [Field K] {k : ℕ}
    (x : Fin k → K) :
    ¬ IsInvertibleMatrix (Matrix.vandermonde x) ↔
      ∃ i j : Fin k, i ≠ j ∧ ¬ IsUnit (x i - x j) :=
  sorry

end Ch14

end
