/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Int.Basic

/-!
# `Bound` and `lenBound`: the bound `M' := M ^ 2 * m` and bit-length `ℓ := len(M)` of
Assumption 4.4.1

The source (Shoup, §4.4) fixes the bound `M` on the absolute values of the entries of the
`m × m` integer matrices `A` and `B`, writes `M' := M ^ 2 * m` for the resulting bound on the
entries of `C := AB`, and then writes `ℓ := len(M)` for the bit-length of `M`.
In mathlib the bit-length function is `Nat.size`, so `ℓ` is `Nat.size M.natAbs` (the source's
`M` is an integer, and `Int.natAbs M` recovers the nonnegative value whose length is meant).
Both are genuinely new reusable data of the item: later running-time estimates of §4.4 and §4.7
insert `M'` and `ℓ` directly, so they are named, directly importable owners rather than unnamed
parameters.
-/

public section

namespace Matrix

/-- `M' := M ^ 2 * m`, the source's bound on the absolute value of the entries of the product
matrix `C := AB` in Assumption 4.4.1. Data-valued (`ℤ`), not a proposition. -/
def Bound (m : ℕ) (M : ℤ) : ℤ :=
  M ^ 2 * (m : ℤ)

/-- Bridge exposing the defining equation of `Matrix.Bound`, so downstream rewriting sees
`M' := M ^ 2 * m` rather than having to unfold the body by hand. -/
theorem Bound_def (m : ℕ) (M : ℤ) : Bound m M = M ^ 2 * (m : ℤ) :=
  sorry

/-- `ℓ := len(M)`, the bit-length of the entry bound `M` of Assumption 4.4.1, defined as
`Nat.size M.natAbs`. This is the source's `len(M)`: the number of bits in the binary
representation of `M`. Data-valued (`ℕ`), not a proposition. -/
def lenBound (M : ℤ) : ℕ :=
  Nat.size M.natAbs

/-- Bridge exposing the defining equation of `Matrix.lenBound`, so downstream rewriting sees
`ℓ := len(M)` as `Nat.size M.natAbs` rather than having to unfold the body by hand. -/
theorem lenBound_def (M : ℤ) : lenBound M = Nat.size M.natAbs :=
  sorry

end Matrix

end
