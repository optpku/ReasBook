/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Int.Defs

/-!
# Example 7.2.9: `ℤ` is an integral domain

Shoup, Example 7.18 (carried under this item's label `Example 7.2.9`): the ring of integers `ℤ` is
an integral domain. In the source's §7.1.2 vocabulary, a zero divisor of a ring `R` is a pair of
non-zero `a b : R` with `a * b = 0`, and an integral domain is a non-trivial ring with no zero
divisors. The example asserts exactly this property of the commutative ring `ℤ`.

The source claim is exactly the canonical mathlib `Prop` instance `Int.instIsDomain`; no new owner
is introduced.
-/

public section

/- Example 7.2.9: Z is an integral domain; the source claim is exactly the canonical mathlib instance Int.instIsDomain. -/
#check (Int.instIsDomain : IsDomain ℤ)

end
