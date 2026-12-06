/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Rat.Defs
public import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.GroupWithZero.Units.Basic

/-!
# Example 6.1.7: nonzero rationals under multiplication

Shoup, Example 6.1.7 (§6.1): the nonzero rational numbers `ℚˣ` under multiplication form an
abelian group, with identity `1` and with `b / a` the inverse of `a / b`.

The source carrier `ℚ*` is represented by mathlib's unit group `ℚˣ = Units ℚ`; a nonzero
rational `a / b` is a unit through `Units.mk0`. The abelian group structure is the canonical
instance `CommGroup ℚˣ` inherited from the commutative monoid `ℚ`, so the source-facing theorem
below records the inverse rule rather than restating the group axioms.
-/

public section

/-- Example 6.1.7: for nonzero rational numbers `a` and `b`, the inverse in `ℚˣ` of the unit
`a / b` is the unit `b / a`. -/
theorem ratUnits_mk0_inv (a b : ℚ) (hab : a / b ≠ 0) (hba : b / a ≠ 0) :
    (Units.mk0 (a / b) hab)⁻¹ = Units.mk0 (b / a) hba := sorry

/-- Example 6.1.7 (companion): the underlying rational of the unit `Units.mk0 (a / b)` is
`a / b`. -/
theorem ratUnits_mk0_val (a b : ℚ) (h : a / b ≠ 0) :
    (Units.mk0 (a / b) h : ℚ) = a / b := sorry

/-- Example 6.1.7 (companion): the identity of `ℚˣ` is the unit with underlying rational `1`. -/
theorem ratUnits_mk0_one : (Units.mk0 (1 : ℚ) one_ne_zero : ℚˣ) = 1 := sorry

/-- Example 6.1.7 (companion): the carrier `ℚ*` consists exactly of the invertible rationals,
i.e. the nonzero rationals. -/
theorem ratUnits_mem_iff_ne_zero (a : ℚ) : (∃ u : ℚˣ, (u : ℚ) = a) ↔ a ≠ 0 := sorry

-- Canonical mathlib owners of the group structure and unit embedding.
#check Units.instCommGroupUnits
#check Units.val_one
#check Units.val_mul
#check Units.val_inv
#check Units.mk0
#check Units.val_mk0
#check Units.mk0_one

end
