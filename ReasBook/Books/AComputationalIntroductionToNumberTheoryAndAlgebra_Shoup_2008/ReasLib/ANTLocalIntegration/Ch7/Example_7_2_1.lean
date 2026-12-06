/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Group.Int.Units
public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Data.Int.Order.Units
public import Mathlib.Algebra.Ring.Int.Field

/-!
# Example 7.2.1: the units of `ℤ` are exactly `±1`, and `ℤ` is not a field

The only units in the ring `ℤ` are `±1`; hence `ℤ` is not a field.

No new owner is introduced. The source's "unit of `ℤ`" is mathlib's `IsUnit` predicate on a raw
element (the packaged form `ℤˣ` is exposed only as an anchor), and "not a field" is the data-free
`IsField` predicate. The canonical owners `Int.isUnit_iff`, `Int.isUnit_eq_one_or`,
`Int.isUnit_eq_or_eq_neg`, `Int.units_eq_one_or`, `Int.isUnit_iff_abs_eq`, and `Int.not_isField`
are reused directly; the two bridges below re-expose them in the source's own phrasing.
-/

public section

namespace Ch7

/-- Example 7.2.1 (1): the only units in the ring `ℤ` are `±1`. An integer `z` is a unit if and
only if `z = 1` or `z = -1`. -/
theorem example_7_2_1_isUnit_iff (z : ℤ) : IsUnit z ↔ z = 1 ∨ z = -1 :=
  sorry

/-- Example 7.2.1 (2): the ring `ℤ` is not a field. -/
theorem example_7_2_1_not_isField : ¬ IsField ℤ :=
  sorry

end Ch7

end

-- Canonical mathlib owners reused by Example 7.2.1, plus the source-facing bridge lemmas.
#check @Int.isUnit_iff
#check @Int.isUnit_eq_one_or
#check @Int.isUnit_eq_or_eq_neg
#check @Int.units_eq_one_or
#check @Int.isUnit_iff_abs_eq
#check @Int.not_isField
#check @Ch7.example_7_2_1_isUnit_iff
#check @Ch7.example_7_2_1_not_isField
