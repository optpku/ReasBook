/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Example 6.5.14

Source: Shoup, Example 6.65, §6.5 Cyclic groups.

The additive group `ℤₙ` has exponent `n`. The exponent of an abelian group `G` is
mathlib's `AddMonoid.exponent G`, the least non-negative `m` with `m • g = 0` for all
`g`, equivalently the non-negative generator of the subgroup of `ℤ` killing `G`
(see `Monoid.exponent_min`). The exact instance for `ℤₙ` is the canonical theorem
`ZMod.exponent : AddMonoid.exponent (ZMod n) = n`. This item is a direct reuse of
that canonical API, so it is recorded as a labeled `#check` block.
-/

open Monoid

/-- Example 6.5.14: the additive group `ℤₙ` (`ZMod n`) has exponent `n`. The reusable
owner is mathlib's `ZMod.exponent`, whose statement is `AddMonoid.exponent (ZMod n) = n`. -/
example (n : ℕ) : AddMonoid.exponent (ZMod n) = n := ZMod.exponent n

-- Example 6.5.14 (canonical owners)
#check @AddMonoid.exponent
#check @ZMod.exponent
#check @Monoid.exponent_min
