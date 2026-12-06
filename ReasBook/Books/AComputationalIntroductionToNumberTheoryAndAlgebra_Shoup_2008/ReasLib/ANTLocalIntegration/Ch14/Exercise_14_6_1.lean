/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Exercise_14_6_1_ExtendedElimination

open Matrix

/-!
# Exercise 14.6.1: extended Gaussian elimination

Extended Gaussian elimination is plain Gaussian elimination modified so that the matrix `X` of the
identity `B = X * A` is computed as well: `X` is initialized to the `m × m` identity matrix, the
three row updates of the plain algorithm (swap, pivot scaling, row addition) are performed on `X`
exactly as on `B`, and at the end `X` is output in addition to `B`. Since each performed step is
multiplication on the left by an invertible elementary matrix `Xₑ`, the output satisfies
`B = X * A` with `X = Xₜ ⋯ X₁`, and hence `X` is invertible.

The computational content (the operation list, the `B`-recursion `iterB`, the `X`-recursion `iterX`,
per-pivot updates `applyOpX_swapRows`/`applyOpX_scaleRow`/`applyOpX_addRow`, the bundled run `Run`
with `fromInitial`, lockstep correctness `x_mul_A_eq_B`, the product form `iterX_eq_prod`, and
invertibility `isUnit_X`) lives in `Ch14.Exercise_14_6_1_ExtendedElimination`; this file records the
source-facing entry for the exercise.
-/

public section

namespace Matrix.ExtendedGaussianElimination

/-- Exercise 14.6.1 (1): extended Gaussian elimination is correct. Starting from the input `A` and
the identity matrix `1` for `X`, the same elementary row operations are applied to `B` and to `X`
(`iterB` and `iterX`), and the run `fromInitial A ops` outputs `X` in addition to `B`, satisfying
`X * A = B`. -/
theorem exercise_14_6_1_extended_gaussian_elimination_part1 {I J R : Type} [CommRing R]
    [Fintype I] [Fintype J] [DecidableEq I] (A : Matrix I J R)
    (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).X * A = (fromInitial A ops).B := sorry

/-- Exercise 14.6.1 (2): the recorded matrix of extended Gaussian elimination is the product
`X = Xₜ ⋯ X₁` of the elementary matrices of the performed operations, in reverse of the order in
which the operations are performed. -/
theorem exercise_14_6_1_extended_gaussian_elimination_part2 {I J R : Type} [CommRing R]
    [Fintype I] [Fintype J] [DecidableEq I] (A : Matrix I J R)
    (ops : List (ElementaryRowOp I R)) :
    (fromInitial A ops).X = ((ops.map ElementaryRowOp.toMatrix).reverse).prod := sorry

/-- Exercise 14.6.1 (3): the recorded matrix `X` output by extended Gaussian elimination is
invertible, since it is a product of the elementary matrices of the performed operations. -/
theorem exercise_14_6_1_extended_gaussian_elimination_part3 {I J R : Type} [Field R]
    [Fintype I] [Fintype J] [DecidableEq I] (A : Matrix I J R)
    (ops : List (ElementaryRowOp I R)) :
    IsUnit (fromInitial A ops).X := sorry

end Matrix.ExtendedGaussianElimination

end
