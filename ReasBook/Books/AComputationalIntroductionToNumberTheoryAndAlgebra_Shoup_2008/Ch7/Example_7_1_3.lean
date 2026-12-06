/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.Rat

/-!
# Example 7.1.3: `ℚ` is a ring

Shoup, §7.1 (printed in the source as "Example 7.3"): the set `ℚ` of rational numbers under the
usual rules of multiplication and addition forms a ring.

Throughout Chapter 7 "ring" means commutative ring with unity, i.e. `[CommRing R]`
(see `Ch7/Definition_7_1_1.lean`). The source's `ℚ` is mathlib's carrier `ℚ = Rat`, whose usual
operations are the canonical mathlib instances: `Rat.instField` supplies `Field ℚ`, and the
hierarchy projection `Field.toCommRing` recovers the source's ring structure `CommRing ℚ`.

No new owner, carrier, operation, or instance is introduced: the item is one labeled, fully
typed canonical `#check` of `CommRing ℚ`.
-/

public section

/- Example 7.1.3: the set `ℚ` of rational numbers under the usual rules of multiplication and
addition forms a ring; in Chapter 7 "ring" means commutative ring with unity, so `ℚ` carries
`CommRing ℚ`. -/
#check (inferInstance : CommRing ℚ)

end
