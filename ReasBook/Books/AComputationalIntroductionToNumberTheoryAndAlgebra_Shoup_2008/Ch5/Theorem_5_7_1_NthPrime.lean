/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.Chebyshev

/-!
# The 1-indexed prime sequence of Theorem 5.7.1

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.3 ("Explicit
estimates"), Theorem 5.19, preserved here under its item label "Theorem 5.7.1", clause (ii)
concerns the book's prime sequence `p₁ = 2, p₂ = 3, …`, indexed by the positive integers.
Mathlib's canonical enumeration `Nat.nth Nat.Prime` is zero-indexed, so the book's sequence is
the shift `n ↦ Nat.nth Nat.Prime (n - 1)`.

This module owns that index convention as `Nat.nthPrimeOneIndexed`, with the unfolding bridge
`Nat.nthPrimeOneIndexed_def` to the canonical zero-indexed enumeration.
-/

@[expose] public section

namespace Nat

/-- The `n`th prime in the book's 1-indexed sequence: `pₙ = nth Nat.Prime (n - 1)`, so
`p₁ = 2`, `p₂ = 3`, and so on. Mathlib's `Nat.nth Nat.Prime` is zero-indexed, hence
`nthPrimeOneIndexed n` is not `nth Nat.Prime n`. -/
noncomputable def nthPrimeOneIndexed (n : ℕ) : ℕ := nth Nat.Prime (n - 1)

/-- `nthPrimeOneIndexed` is the shift of mathlib's zero-indexed `Nat.nth Nat.Prime` by one:
`pₙ = nth Nat.Prime (n - 1)`. -/
theorem nthPrimeOneIndexed_def (n : ℕ) : nthPrimeOneIndexed n = nth Nat.Prime (n - 1) :=
  rfl

end Nat
