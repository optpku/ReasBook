/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.GroupWithZero.Units.Basic
public import Mathlib.Algebra.Field.IsField
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.Ring.Rat

/-!
# Example 7.2.3: every non-zero rational is a unit, hence `ℚ` is a field

Every non-zero element of `ℚ` is a unit; consequently `ℚ` is a field.

No new owner is introduced. The source's "unit of `ℚ`" is mathlib's `IsUnit` predicate on a raw
element (the inverse is supplied by the ambient `GroupWithZero`/`Field` structure, not written out),
and "`ℚ` is a field" is the data-free `IsField` predicate. The canonical facts
`isUnit_iff_ne_zero` (specialized to `ℚ`) and `Field.toIsField` (from `Rat.instField`) are checked
directly.
-/

public section

namespace Ch7

end Ch7

end

/- Example 7.2.3: every non-zero element of `ℚ` is a unit, hence `ℚ` is a field. -/
#check (fun q : ℚ ↦ (isUnit_iff_ne_zero (a := q) : IsUnit q ↔ q ≠ 0))
#check (Field.toIsField ℚ : IsField ℚ)
