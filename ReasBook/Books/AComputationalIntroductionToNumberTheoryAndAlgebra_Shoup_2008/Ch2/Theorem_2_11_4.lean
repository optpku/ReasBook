/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient

/-!
# Theorem 2.11.4: the divisor sum of Euler's totient

Source (Shoup, Theorem 2.40, §2.9 "Summations over divisors"):

> For every positive integer `n`, we have `∑_{d ∣ n} φ(d) = n`.

This is exactly mathlib's `Nat.sum_totient`, where `Nat.totient` is Euler's `φ` on the positive
integers and `n.divisors` is the finset of positive divisors of `n`. Mathlib states the identity
for every `n : ℕ` (for `n = 0` both sides are `0`, the empty divisor sum), which covers the
source's restriction to positive `n`. The item is therefore pure canonical reuse: a labeled
`#check` block, with no new owner, alias, or declaration.
-/

public section

/- Theorem 2.11.4 (Shoup, Theorem 2.40): for every positive integer `n`,
`∑_{d ∣ n} φ(d) = n`, i.e. `n.divisors.sum φ = n` in mathlib. -/
#check @Nat.sum_totient

/-! Companion checks: `Nat.totient` pins Euler's `φ`, and `Nat.sum_totient'` records the
equivalent presentation as a filtered sum over `range (n + 1)`. -/
#check @Nat.totient
#check @Nat.sum_totient'

end
