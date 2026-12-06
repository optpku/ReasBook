/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.ZMod.Basic

/-!
# Canonical representatives of residue classes

For `n ≠ 0`, every residue class `α : ZMod n` has a least nonnegative representative
`α.val : ℕ`. The characterization below records that a natural number is this representative
exactly when it lies below `n` and maps back to `α`, which expresses both existence and
uniqueness of the representative.
-/

public section

namespace ZMod

/-- For `n ≠ 0`, a residue class `α : ZMod n`, and a natural number `a`, one has
`a = α.val` if and only if `a < n` and `(a : ZMod n) = α`. -/
theorem val_eq_iff {n : ℕ} [NeZero n] (α : ZMod n) (a : ℕ) :
    a = α.val ↔ a < n ∧ (a : ZMod n) = α :=
  sorry

end ZMod

end
