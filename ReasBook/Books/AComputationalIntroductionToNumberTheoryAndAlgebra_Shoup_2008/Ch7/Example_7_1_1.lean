/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Example 7.1.1: the integers form a ring

Shoup, Example 7.1: the set `ℤ` under the usual rules of multiplication and addition forms a
ring, where throughout Chapter 7 "ring" means commutative ring with unity
(Definition 7.1.1, formalized as `CommRing`). The canonical owner of this structure is
mathlib's instance `Int.instCommRing`; no new carrier, operation, or ring axiom is introduced.
-/

/-- Example 7.1.1: `ℤ`, with its usual addition and multiplication, is a ring in the Chapter 7
sense, i.e. a commutative ring with unity; the canonical instance is `Int.instCommRing`. -/
example : CommRing ℤ := Int.instCommRing
