/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Data.Nat.Log

/-!
# Primes of a given bit length (`Remark 5.2.1` foundation)

This role module owns the concrete finset behind the source's "how many primes there are of a
given bit length": `Nat.primesBE k` is the finset of primes `p` whose binary length is `k`, i.e.
those in the window `2 ^ k ≤ p ≤ 2 ^ (k + 1) - 1`. It is a plain `Finset ℕ` computed by
`Finset.filter`, mirroring mathlib's canonical `Nat.primesLE` / `Nat.primesBelow` owners in
`Mathlib.NumberTheory.PrimeCounting`.

The interval object `Nat.primesBetween` discussed by the same source item is *not* owned here: since
`m < p` already forces `p ≠ 0`, membership in `Nat.primesBetween m` has a clean reading through the
canonical `Nat.log2` — the prime lies in the bit-length level of *itself*. That bridge, together
with the count readings and the contrast with Chebyshev's theorem, lives in
`Ch5/Remark_5_2_1.lean`, which imports this module.
-/

@[expose] public section

namespace Nat

/-- The primes of a given bit length `k`, i.e. the primes `p` with `2 ^ k ≤ p ≤ 2 ^ (k + 1) - 1`,
as a `Finset ℕ`. This formalises the source's "primes of a given bit length" through the window of
the floor `Nat.log2` level `k`, without introducing a chapter-local bit-length predicate; it
mirrors mathlib's `Nat.primesLE`. -/
def primesBE (k : ℕ) : Finset ℕ := (Finset.Icc (2 ^ k) (2 ^ (k + 1) - 1)).filter Nat.Prime

/-- Membership specification for `Nat.primesBE`: `p` is a prime of bit length `k` exactly when
`2 ^ k ≤ p ≤ 2 ^ (k + 1) - 1`. -/
theorem mem_primesBE {k p : ℕ} :
    p ∈ primesBE k ↔ 2 ^ k ≤ p ∧ p ≤ 2 ^ (k + 1) - 1 ∧ p.Prime :=
  sorry

/-- Nonemptiness of a bit-length window: for every `k ≥ 1` the window `[2 ^ k, 2 ^ (k + 1) - 1]`
devised by `Nat.primesBE` contains at least one prime, so the source's count "primes of bit length
`k`" is positive for every `k ≥ 1`. This is mathlib's `Nat.exists_prime_lt_and_le_two_mul`
(Bertrand's postulate) read at the level `2 ^ k`. -/
theorem primesBE_nonempty {k : ℕ} (hk : 0 < k) : (primesBE k).Nonempty :=
  sorry

end Nat
