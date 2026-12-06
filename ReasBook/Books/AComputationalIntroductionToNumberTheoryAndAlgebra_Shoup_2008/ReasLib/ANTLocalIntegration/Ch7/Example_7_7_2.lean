/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic

/-! # Example 7 7 2: local Statement stage, source chapter7. -/

@[expose] public section

namespace ANT.Ch7

def unitPowerHom (p d : ℕ) : (ZMod p)ˣ →* (ZMod p)ˣ where
  toFun := fun a ↦ a ^ d
  map_one' := one_pow d
  map_mul' := fun a b ↦ mul_pow a b d

/-- Positive divisor powers form the unique subgroup of the indicated order. -/
theorem prime_units_power_subgroup (p d : ℕ) [Fact p.Prime] (hodd : p ≠ 2)
    (hd : 0 < d) (hdiv : d ∣ p - 1) :
    Nat.card (unitPowerHom p d).range = (p - 1) / d ∧
    (∀ H : Subgroup (ZMod p)ˣ, Nat.card H = (p - 1) / d → H = (unitPowerHom p d).range) ∧
    (∀ a : (ZMod p)ˣ, a ∈ (unitPowerHom p d).range ↔ a ^ ((p - 1) / d) = 1) := by sorry

end ANT.Ch7

end
