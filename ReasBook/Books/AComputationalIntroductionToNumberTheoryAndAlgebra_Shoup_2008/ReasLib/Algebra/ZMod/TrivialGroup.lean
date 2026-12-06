/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Triviality of the additive group `ZMod n`

For every `n : ℕ`, the additive group `ZMod n` is trivial exactly when `n = 1`: the carrier is
then a single element. This module exposes the `Prop`-valued predicate `ZMod.IsTrivialAddGroup`
together with its characterization by the modulus and the direct consequence of the hypothesis
`n = 1`. The carrier is the canonical `ZMod n`, so no additional data is bundled.
-/

public section

namespace ZMod

/-- The additive group `ZMod n` is trivial when its carrier is a single element. -/
@[expose] def IsTrivialAddGroup (n : ℕ) : Prop :=
  Subsingleton (ZMod n)

/-- The additive group `ZMod n` is trivial if and only if the modulus is `1`. -/
theorem isTrivialAddGroup_iff (n : ℕ) : IsTrivialAddGroup n ↔ n = 1 := sorry

/-- If `n = 1`, then the additive group `ZMod n` is trivial. -/
theorem isTrivialAddGroup (n : ℕ) (h : n = 1) : IsTrivialAddGroup n := sorry

end ZMod

end
