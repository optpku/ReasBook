/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Ring.Int.Units
public import Mathlib.Algebra.Group.Int.Defs

/-!
# Example 6.1.5: `{±1}` under multiplication is an abelian group

Shoup, Example 6.5 (§6.1): the set of integers `{±1}` under multiplication forms an abelian
group, with `1` being the identity and `-1` its own inverse.

Translation dictionary used below:
* the source's carrier `{±1}` is mathlib's unit group `ℤˣ` of invertible integers;
* multiplication, `1`, `-1`, and inverses are the `Units` operations on `ℤˣ`;
* the set description `{±1}` is mathlib's `Int.units_eq_one_or`, restated at the level of the
  underlying integer by `units_mem_iff`.

The "abelian group" clause is not reproved: mathlib already owns it as the canonical instance
`CommGroup ℤˣ`, obtained automatically from `CommMonoid ℤ` via `Units.instCommGroupUnits`.
-/

public section

/-- Example 6.1.5 (1): the carrier `{±1}` of the source is exactly the unit group `ℤˣ`; the
underlying integer of every element of `ℤˣ` is `1` or `-1`. -/
theorem units_mem_iff (u : ℤˣ) : (u : ℤ) = 1 ∨ (u : ℤ) = -1 := sorry

/-- Example 6.1.5 (2): `-1` is its own inverse in the group `{±1} = ℤˣ`. -/
theorem negOne_inv : ((-1 : ℤˣ))⁻¹ = -1 := sorry

/-- Example 6.1.5 (3): `1` is the identity of the group `{±1} = ℤˣ`. -/
theorem one_mul_units (u : ℤˣ) : 1 * u = u := sorry

-- Canonical mathlib owners of the source's group structure on `{±1}`.
#check Int.units_eq_one_or
#check Units.instCommGroupUnits
#check Units.val_one
#check Units.val_mul
#check Units.val_inv_eq_inv_val
example : CommGroup ℤˣ := inferInstance

end
