/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Power-of-two bases

A natural number `B` is a power of two when it has the form `2 ^ k` for some exponent `k`.
Such bases are the standard setting for binary and roughly-pencil integer arithmetic, where
scaling by the base is a shift of the digit expansion. In that setting the base is fixed once
and for all, and taking it to be a power of two makes the digit-level operations especially
convenient.

The canonical arithmetic anchor for this notion is the 2-adic decomposition of a nonzero
natural number `B = 2 ^ k * m` with `m` odd; the case `m = 1` is precisely the statement that
`B` is a power of two.
-/

@[expose] public section

namespace Ch3

/-- A base `B : ℕ` is a power of two when `∃ k : ℕ, B = 2 ^ k`. This is the attribute a
fixed power-of-two base carries, resting on the canonical 2-adic decomposition
`Nat.exists_eq_two_pow_mul_odd`: a nonzero `B` writes `B = 2 ^ k * m` with `m` odd, and the case
`m = 1` is exactly `B = 2 ^ k`. -/
def IsPowerOfTwoBase (B : ℕ) : Prop :=
  ∃ k : ℕ, B = 2 ^ k

end Ch3

end
