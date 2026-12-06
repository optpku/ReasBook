/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.IntCubeModSeven

/-!
# The equation `7 * y ^ 3 + 2 = z ^ 3` has no integer solutions

The mod-`7` residue behaviour of cubes rules out `z ^ 3 ≡ 2 (mod 7)`, which is what the left-hand
side of `7 * y ^ 3 + 2 = z ^ 3` requires. The natural-number obstruction is recorded first, and the
integer statement follows from it.
-/

@[expose] public section

namespace Nat

/-- Every cube of a natural number is congruent modulo `7` to `0`, `1` or `6`. -/
theorem cubeModSeven (n : ℕ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 :=
  sorry

/-- No natural numbers solve `7 * y ^ 3 + 2 = z ^ 3`. -/
theorem cubeMulSeven_add_two_ne_cube (y z : ℕ) : 7 * y ^ 3 + 2 ≠ z ^ 3 :=
  sorry

end Nat

namespace Int

/-- The Diophantine equation `7 * y ^ 3 + 2 = z ^ 3` has no integer solutions `y, z`. -/
theorem seven_mul_cube_add_two_ne_cube (y z : ℤ) : 7 * y ^ 3 + 2 ≠ z ^ 3 :=
  sorry

end Int
