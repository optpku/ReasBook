/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.Ring.Unbundled.Rat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.TypeTags.Basic

/-!
# The sign character `ℚ* → ℤ₂`

Reusable foundation for Shoup, Exercise 6.35 (carried under this item's label `Exercise 6.4.14`,
§6.4 Group homomorphisms and isomorphisms). The source's `ℚ*` is mathlib's unit group `ℚˣ` of the
field `ℚ`, and the source's `ℤ₂` is the multiplicative cyclic group of order two. The sign character
records whether a nonzero rational is positive (`0`) or negative (`1`), reading `ℤ₂` additively as
`ZMod 2` and passing to the multiplicative group via `Multiplicative (ZMod 2)`.

The reusable owner is `Ch6.ratSign : ℚˣ →* Multiplicative (ZMod 2)`; its value law and the
dictionary to the order predicate on `ℚ` are exposed by the companion lemmas below.
-/

public section

universe u

namespace Ch6

/-- The sign character of the multiplicative group `ℚ* = ℚˣ` of nonzero rationals, with values in
the multiplicative cyclic group `ℤ₂ = Multiplicative (ZMod 2)`: the positive rationals are sent to
`1` and the negative rationals to the nontrivial element `-1`, encoded additively as `0` and `1`. -/
noncomputable def ratSign : ℚˣ →* Multiplicative (ZMod 2) where
  toFun q := Multiplicative.ofAdd (if 0 < (q : ℚ) then 0 else 1)
  map_one' := sorry
  map_mul' := sorry

/-- Value law for the sign character of Exercise 6.4.14: a nonzero rational `q` is sent to `0` in
`ZMod 2` (i.e. to `1` in `Multiplicative (ZMod 2)`) exactly when `q > 0`, and to `1` otherwise. -/
theorem ratSign_apply (q : ℚˣ) :
    Multiplicative.toAdd (ratSign q) = if 0 < (q : ℚ) then 0 else 1 :=
  sorry

/-- The sign character detects positivity: `ratSign q` is the trivial element of `ℤ₂` if and only if
the underlying rational `q` is positive. -/
theorem ratSign_eq_one_iff (q : ℚˣ) : ratSign q = 1 ↔ 0 < (q : ℚ) :=
  sorry

/-- The sign character is negation-equivariant: negation exchanges the two generators of `ℤ₂`, so
`ratSign (-q)` is the inverse of `ratSign q`. -/
theorem ratSign_neg_eq (q : ℚˣ) : ratSign (-q) = (ratSign q)⁻¹ :=
  sorry

end Ch6

end

-- Canonical mathlib owners reused by the sign-character foundation: the unit group `ℚˣ` of `ℚ`,
-- the cyclic group `ZMod 2` and its multiplicative reading `Multiplicative (ZMod 2)`, the
-- additive-to-multiplicative dictionary `Multiplicative.ofAdd`, and the positivity predicate.
#check @Rat.num_pos
#check @Multiplicative.ofAdd
#check @Multiplicative.toAdd
#check @Multiplicative.commGroup
#check Ch6.ratSign
#check @Ch6.ratSign_apply
#check @Ch6.ratSign_eq_one_iff
#check @Ch6.ratSign_neg_eq
