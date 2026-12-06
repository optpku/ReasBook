/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Basic

/-!
# The unit law of a surjective multiplicative map of rings

For a multiplicative map `f : R → R'` between rings that is surjective, the value `f 1` is
automatically the unit of `R'`. Choosing `a : R` with `f a = 1`, one computes
`f 1 = f 1 * 1 = f 1 * f a = f (1 * a) = f a = 1`. Thus a surjective multiplicative map satisfies
the unital clause of the ring-homomorphism definition without assuming it.
-/

public section

universe u v

namespace ReasLib.Algebra.Ring

/-- If `f : R → R'` is a multiplicative map between rings and is surjective, then `f 1 = 1`. -/
theorem map_one_of_surjective {R : Type u} {R' : Type v} [Ring R] [Ring R'] (f : R → R')
    (hmul : ∀ x y, f (x * y) = f x * f y) (hsurj : Function.Surjective f) :
    f 1 = 1 := sorry

end ReasLib.Algebra.Ring
