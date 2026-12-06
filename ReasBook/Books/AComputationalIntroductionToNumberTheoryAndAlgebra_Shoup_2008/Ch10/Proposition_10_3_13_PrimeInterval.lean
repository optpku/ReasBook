/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Real.Basic
public import Mathlib.NumberTheory.PrimeCounting

/-!
# The ℓ-bit prime count `π(2^ℓ) - π(2^(ℓ-1))`

Source (Shoup, §10.3.3): for an integer `ℓ ≥ 2`, the number of ℓ-bit primes, i.e. of primes in the
interval `{2^(ℓ-1), …, 2^ℓ - 1}`, is `π(2^ℓ) - π(2^(ℓ-1))`, where `π` is the prime-counting
function of §5.1. Bertrand's postulate (Theorem 5.8) implies this count is positive for all `ℓ ≥ 2`.
The ratio `2^(ℓ-1) / (π(2^ℓ) - π(2^(ℓ-1)))` is the denominator object of the ℓ-bit Miller–Rabin
failure bound of Proposition 10.3.13.

This module owns that concrete count as the explicit natural-number datum `twoPowPrimeCount ℓ`,
built from the canonical owner `Nat.primeCounting` of `π`, together with its defining unfolding and
its positivity. It is independent of the source-facing proposition and is reusable by later §10.3.3
items that need the ℓ-bit prime density.
-/

@[expose] public section

namespace Ch10

/-- The number of ℓ-bit primes, i.e. of primes in the interval `{2^(ℓ-1), …, 2^ℓ - 1}`: the
concrete natural-number count `π(2^ℓ) - π(2^(ℓ-1))` built from the canonical prime-counting
function `Nat.primeCounting`. This is the denominator object `π(2^ℓ) - π(2^(ℓ-1))` of the ℓ-bit
Miller–Rabin failure bound of Proposition 10.3.13. -/
noncomputable def twoPowPrimeCount (l : ℕ) : ℕ :=
  Nat.primeCounting (2 ^ l) - Nat.primeCounting (2 ^ (l - 1))

/-- The defining unfolding of `twoPowPrimeCount`: the ℓ-bit prime count is
`π(2^ℓ) - π(2^(ℓ-1))`, the canonical prime count `Nat.primeCounting` read at `2^ℓ` and `2^(ℓ-1)`.
This is the bridge used to transport `Nat.primeCounting` lemmas to the ℓ-bit interval surface. -/
theorem twoPowPrimeCount_def (l : ℕ) :
    twoPowPrimeCount l = Nat.primeCounting (2 ^ l) - Nat.primeCounting (2 ^ (l - 1)) :=
  sorry

/-- Positivity of the ℓ-bit prime count for `ℓ ≥ 2`: there is at least one ℓ-bit prime, i.e.
`π(2^ℓ) - π(2^(ℓ-1)) > 0`, the Bertrand's postulate (Theorem 5.8) step that makes the ratio
`2^(ℓ-1) / (π(2^ℓ) - π(2^(ℓ-1)))` of Proposition 10.3.13 well defined and positive. -/
theorem twoPowPrimeCount_pos {l : ℕ} (hl : 2 ≤ l) : 0 < twoPowPrimeCount l :=
  sorry

end Ch10
