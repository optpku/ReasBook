/-
Authors: Yankun Wang
-/

module

public import Mathlib.GroupTheory.Exponent
public import Mathlib.Data.ZMod.Basic

/-!
# Example 6.5.16: the exponent of `Z*_15`

Shoup, Example 6.67, §6.5 Cyclic groups: the multiplicative group `Z*_15 = (ZMod 15)ˣ`
has exponent `4`. The source's exponent (Definition 6.5.4, `mG = {0_G}`) is mathlib's
multiplicative `Monoid.exponent G`, the least positive `m` with `g ^ m = 1` for all `g`,
or `0` if no such `m` exists. The four units are `[1]`, `[2]`, `[4]`, `[7]` (Example 6.26),
i.e. the classes `±1`, `±2`, `±4`, `±7`.
-/

public section

open Monoid

namespace Ch6

/-- Example 6.5.16: the multiplicative group `Z*_15 = (ZMod 15)ˣ` has exponent `4`, i.e.
`Monoid.exponent (ZMod 15)ˣ = 4`. -/
theorem monoidExponent_unitsFifteen : Monoid.exponent (ZMod 15)ˣ = 4 := sorry

/-- Companion to Example 6.5.16: every unit modulo `15` satisfies `u ^ 4 = 1`, the
multiplicative form of the source condition `4G = {1_G}`. -/
theorem unitsFifteen_pow_four_eq_one (u : (ZMod 15)ˣ) : u ^ 4 = 1 := sorry

/-- Companion to Example 6.5.16: `4` is least among the positive integers killing every
unit modulo `15`, i.e. `4 ≤ k` for every `k > 0` with `u ^ k = 1` for all units `u`. -/
theorem four_le_of_forall_pow_eq_one {k : ℕ} (hk0 : 0 < k)
    (hk : ∀ u : (ZMod 15)ˣ, u ^ k = 1) : 4 ≤ k := sorry

end Ch6
