/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Exponent

/-!
# Example 6.5.13

Source: Shoup, Example 6.64, §6.5 Cyclic groups.

The source sentence: "The additive group `ℤ` has exponent 0."

Section 6.5 defines the exponent of an abelian group `G` as the least positive integer `n`
with `n • g = 0` for every `g : G`, and `0` when no such positive integer exists (Shoup,
Definition 6.30, formalized in `Ch6/Definition_6_5_4.lean`). Mathlib already owns this
invariant as `AddMonoid.exponent G`, the additive form of `Monoid.exponent`. For the
additive group `ℤ`, no positive integer kills `ℤ`, so the exponent is `0` by the
no-killing-integer convention. This is a direct instance computation against that
canonical owner; the reusable surface is mathlib's `AddMonoid.exponent` together with its
zero-exponent characterizations `AddMonoid.exponent_eq_zero_iff` and
`AddMonoid.exponent_eq_zero_iff_forall`, where the witness is `n • (1 : ℤ) = n ≠ 0` for
every positive `n`.
-/

/-- Example 6.5.13: the additive group `ℤ` has exponent `0`. The reusable owner is
mathlib's `AddMonoid.exponent`, and the claim is the concrete computation
`AddMonoid.exponent ℤ = 0`; the proof-stage witness is `n • (1 : ℤ) = n ≠ 0` for every
positive `n`, via `AddMonoid.exponent_eq_zero_iff_forall`. -/
example : AddMonoid.exponent ℤ = 0 := sorry

-- Example 6.5.13 (canonical owners)
#check @AddMonoid.exponent
#check @AddMonoid.ExponentExists
#check @AddMonoid.exponent_eq_zero_iff
#check @AddMonoid.exponent_eq_zero_iff_forall
#check @Monoid.exponent_multiplicative
