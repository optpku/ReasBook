/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.Algebra.Ring.Pi

/-!
# Example 7.2.7: units in `Map(I, R)` are pointwise units

Example 7.2.7 (book number 7.16): if `I` is a set and `R` is a ring, then the units in
`Map(I, R)` are those functions `f : I → R` such that `f i ∈ Rˣ` for all `i ∈ I`.

This is the ring specialization of mathlib's general `Pi.isUnit_iff` for a family of monoids:
`f` is a unit of the pointwise ring `Map(I, R) = I → R` exactly when `IsUnit (f i)` holds for
every `i`.
-/

public section

/-
Example 7.2.7

If `I` is a set and `R` is a ring, then the units in `Map(I, R) = I → R` are exactly the
functions `f : I → R` such that `f i` is a unit of `R` for all `i`. This is the
constant-family case of Mathlib's `Pi.isUnit_iff`.
-/
#check @Pi.isUnit_iff

end
