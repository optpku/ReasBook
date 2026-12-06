/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Order.Floor.Ring

/-!
# Two-sided bounds for the floor of an integer multiple

For an element `x` of a linear ordered ring equipped with a floor, the floor of `2 * x` is
sandwiched between the doubled floor of `x` and the next integer above it:

`2 * ⌊x⌋ ≤ ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1`.

The lower bound is the subadditivity of the floor specialized to the two equal summands `x`, and
the upper bound records that doubling the floor can fall short of the floor of the double by at
most one. Both bounds are stated at the natural typeclass level of the mathlib floor API, so that
they apply to `ℝ`, to `ℚ`, and to any other linear ordered ring with a floor.
-/

@[expose] public section

namespace Int

/-- The lower bound for the floor of a doubled element: in a linear ordered ring with a floor,
`2 * ⌊x⌋ ≤ ⌊2 * x⌋`. -/
theorem floor_two_mul_lower {R : Type u} [Ring R] [LinearOrder R] [FloorRing R]
    [IsOrderedRing R] (x : R) : 2 * ⌊x⌋ ≤ ⌊2 * x⌋ := sorry

/-- The upper bound for the floor of a doubled element: in a linear ordered ring with a floor,
`⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1`. -/
theorem floor_two_mul_upper {R : Type u} [Ring R] [LinearOrder R] [FloorRing R]
    [IsOrderedRing R] (x : R) : ⌊2 * x⌋ ≤ 2 * ⌊x⌋ + 1 := sorry

end Int

end
