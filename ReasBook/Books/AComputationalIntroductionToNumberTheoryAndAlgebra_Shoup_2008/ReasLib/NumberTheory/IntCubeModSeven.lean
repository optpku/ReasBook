/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq

/-!
# Cubes modulo `7` and cube scaling by `7`

Every integer cube is congruent modulo `7` to one of `0`, `1` or `6`; equivalently, congruence to
`2`, `3`, `4` or `5` classes is an obstruction to being a cube. The scaling identity
`(7 * a) ^ 3 = a ^ 3 * 343` records how multiplication by `7` acts on cubes.
-/

@[expose] public section

namespace Int

/-- Every integer cube is congruent modulo `7` to `0`, `1` or `6`. -/
theorem cubeModSeven (n : ℤ) : n ^ 3 % 7 = 0 ∨ n ^ 3 % 7 = 1 ∨ n ^ 3 % 7 = 6 :=
  sorry

/-- Scaling by `7` multiplies the cube by `343`: `(7 * a) ^ 3 = a ^ 3 * 343`. -/
theorem cubeMulSeven (a : ℤ) : (7 * a) ^ 3 = a ^ 3 * 343 :=
  sorry

end Int
