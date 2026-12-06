/-
Authors: Yankun Wang
-/

module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.ZMod.Basic

/-!
# Theorem 2.7.3: Fermat's little theorem

Source (§2.7, Theorem 2.14 in Shoup). For every prime `p` and every `α ∈ Z_p`, we have
`α ^ p = α`. Translation: the residue ring `Z_p` is `ZMod p`, primality is the canonical
instance assumption `[Fact p.Prime]`, and the equation is taken in `ZMod p` for all elements,
including `0`.

Statements only; every proof body is `:= sorry`.
-/

namespace ZMod

public section

/-- Theorem 2.7.3 (Shoup, Theorem 2.14, Fermat's little theorem): for every prime `p` and every
`α : ZMod p` we have `α ^ p = α`. -/
theorem fermat_pow_card (p : ℕ) [Fact p.Prime] (α : ZMod p) : α ^ p = α := by
  simpa only [ZMod.card] using (FiniteField.pow_card α)

end

end ZMod
