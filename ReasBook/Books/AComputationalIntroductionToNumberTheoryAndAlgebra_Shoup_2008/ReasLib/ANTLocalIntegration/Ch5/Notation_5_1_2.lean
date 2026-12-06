/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Notation_5_1_1
public import Mathlib.NumberTheory.PrimeCounting

/-!
# Notation 5.1.2: summations and products over primes

Chebyshev's theta function is an example of a summation over primes, and in this chapter many
functions are defined by sums or products over primes. Following the usual number-theoretic
convention, a summation or product over the variable `p` that is not specified otherwise runs over
the primes. For example, `π(x) = ∑_{p ≤ x} 1`.

In this library the convention is realized by the finite set `Nat.primesLE n` of primes at most
`n` and the count `Nat.primeCounting n = (primesLE n).card` (mathlib's scoped notation `π n`).
For a real cutoff `x` the project reads these at `⌊x⌋₊`, the convention already used by
`Nat.primeCountingReal`, `Chebyshev.theta`, and the prime sums and products of §5. No new
summation operator is introduced; a prime-restricted sum is an ordinary `Finset.sum` over
`Nat.primesLE ⌊x⌋₊`.

Notation 5.1.2: the canonical owners of the `p ≤ x` convention are `Nat.primesLE`,
`Nat.primeCounting`, and the real-cutoff count `Nat.primeCountingReal`.
-/
-- The finite set of primes `p ≤ n` and the prime counts it feeds; `π` is scoped notation for
-- `Nat.primeCounting`. These already own the summation-over-primes convention of this chapter.
#check Nat.primesLE
#check Nat.primeCounting
#check Nat.primeCountingReal

open scoped Nat.Prime

namespace Nat

@[expose] public section

/-- The example of the prime-indexing convention: the constant sum of `1` over the primes
`p ≤ x` is the real-indexed prime count `π(x)`. Equivalently `π x = ∑ p ∈ primesLE ⌊x⌋₊, 1`. -/
theorem primeCountingReal_eq_sum_primesLE_one (x : ℝ) :
    ∑ p ∈ primesLE ⌊x⌋₊, (1 : ℕ) = primeCountingReal x :=
  sorry

end

end Nat
