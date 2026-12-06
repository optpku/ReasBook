/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_4_1

/-!
# The sieve of Eratosthenes and the prime family `Nat.primesLE`

The executable sieve `Nat.sieve` of Algorithm 5.4.1 ends with the flag `(Nat.sieve n).flag m` equal
to `1` exactly for the primes `2 ≤ m ≤ n`. Together with the description of mathlib's prime
finset `Nat.primesLE`, this identifies the primes produced by the sieve with the entries of
`Nat.primesLE n`, the family of small primes scanned by trial-division steps.
-/

@[expose] public section

namespace ReasLib.NumberTheory.Sieve

open Nat (primesLE)

/-- For a sieve limit `2 ≤ s`, membership in the prime family `Nat.primesLE s` is equivalent to
lying in the source range `2 ≤ p ≤ s` and being flagged `1` by the end state `Nat.sieve s` of the
sieve of Eratosthenes. -/
theorem primesLE_mem_iff_sieve_flag {s p : ℕ} (hs : 2 ≤ s) :
    p ∈ primesLE s ↔ 2 ≤ p ∧ p ≤ s ∧ (Nat.sieve s).flag p = 1 := sorry

end ReasLib.NumberTheory.Sieve
