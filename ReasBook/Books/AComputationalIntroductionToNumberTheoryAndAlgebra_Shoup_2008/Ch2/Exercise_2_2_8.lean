/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.SevenMulCubeAddTwo

public section

/-!
# Exercise 2.2.8: `7 * y ^ 3 + 2 = z ^ 3` has no solutions in `ℤ`

Source line 1600 is printed as `EXERCISE 2.10`. It asks to show that the Diophantine equation
`7 * y ^ 3 + 2 = z ^ 3` has no solutions `y, z ∈ ℤ`. The pipeline label is `Exercise 2.2.8`.

The reusable mathematics is owned by `Int.seven_mul_cube_add_two_ne_cube` in
`ReasLib.NumberTheory.SevenMulCubeAddTwo`; this file records the source-facing statement.
-/

/- Exercise 2.2.8 (source: EXERCISE 2.10): the Diophantine equation `7 * y ^ 3 + 2 = z ^ 3` has
no solutions `y, z ∈ ℤ`. -/
#check (Int.seven_mul_cube_add_two_ne_cube : ∀ y z : ℤ, 7 * y ^ 3 + 2 ≠ z ^ 3)
