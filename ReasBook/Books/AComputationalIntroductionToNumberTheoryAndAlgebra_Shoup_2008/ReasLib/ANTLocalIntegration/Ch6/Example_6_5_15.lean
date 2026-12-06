/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Example 6.5.15

Source: Shoup, Example 6.66, §6.5 Cyclic groups.

The additive group `ZMod n₁ × ZMod n₂` has exponent `Nat.lcm n₁ n₂`, the concrete
specialization of `AddMonoid.exponent_prod` using `ZMod.exponent`.
-/

@[expose] public section

/-- Example 6.5.15: the additive group `ZMod n₁ × ZMod n₂` has exponent the least
common multiple of `n₁` and `n₂`. -/
theorem addExponent_zmod_prod (n₁ n₂ : ℕ) :
    AddMonoid.exponent (ZMod n₁ × ZMod n₂) = Nat.lcm n₁ n₂ := sorry
