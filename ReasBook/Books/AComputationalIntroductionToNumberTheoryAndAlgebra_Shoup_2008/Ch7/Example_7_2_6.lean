/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Group.Prod

public section

/-
Example 7.2.6

For rings `R₁, …, Rₖ`, the multiplicative group of units of the direct
product `R₁ × ⋯ × Rₖ` identifies with `R₁ˣ × ⋯ × Rₖˣ`, and a tuple
`(a₁, …, aₖ)` has a multiplicative inverse if and only if every `aᵢ` does.
The two statements are the canonical mathlib equivalences of unit groups
of products and the coordinate-wise unit criteria; the ring hypothesis is
specialized to `Monoid` since only multiplication and identity are used.
-/
#check @MulEquiv.piUnits
#check @MulEquiv.prodUnits
#check @Pi.isUnit_iff
#check @Prod.isUnit_iff
