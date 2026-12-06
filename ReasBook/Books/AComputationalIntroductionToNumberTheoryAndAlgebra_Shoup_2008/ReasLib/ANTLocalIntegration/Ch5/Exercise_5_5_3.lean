/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.NumberTheory.PrimeCounting
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_1_NthPrime

/-!
# Exercise 5.5.3: the `n`th prime is asymptotically equivalent to `n log n`

Shoup, *A Computational Introduction to Number Theory and Algebra*, §5.5.1 ("The prime number
theorem"), source Exercise 5.21 (item label "Exercise 5.5.3"): using the prime number theorem,
show that `pₙ ∼ n log n`, where `pₙ` denotes the `n`th prime. The item label is preserved
verbatim even though the source numbers the exercise 5.21.

The book's `∼` is the asymptotic equivalence of §3.1, owned by mathlib's canonical
`Asymptotics.IsEquivalent` with its scoped notation `~[atTop]`, the same vocabulary used by the
neighbouring §5.5 asymptotics (`Ch5.Theorem_5_5_1`). The book's `pₙ` is the canonical `n`th prime
`Nat.nth Nat.Prime n` (0-indexed; the shift by one from the book's 1-indexing is invisible to
asymptotic equivalence) and the book's `n log n` is the index function
`fun n : ℕ ↦ (n : ℝ) * Real.log n`. The prime number theorem (`Ch5.Theorem_5_5_1`) is a proof
input to this exercise, not a hypothesis of its statement, so it does not appear as a parameter.

No new mathematical data, class, or notation is introduced: the statement is the source prose read
directly against those existing owners. The main theorem and its companions are Proposition-valued;
their proofs are deferred to the refinement and proof stages.
-/

@[expose] public section

open Filter Real
open scoped Asymptotics Topology

namespace Nat

/-- Exercise 5.5.3 (1) (Shoup, Exercise 5.21, §5.5.1): using the prime number theorem, the `n`th
prime `pₙ` is asymptotically equivalent to `n log n`, that is `pₙ ∼ n log n`. The book's `pₙ`
is the canonical `n`th prime `Nat.nth Nat.Prime n` and the book's `n log n` is the function
`fun n : ℕ ↦ (n : ℝ) * log n` of the index, so this reads as
`fun n ↦ (nth Nat.Prime n : ℝ)` is `~[atTop]`-equivalent to `fun n ↦ (n : ℝ) * log n`, where
`~[atTop]` is mathlib's `Asymptotics.IsEquivalent`. The book indexes primes by the positive
integers while `Nat.nth` indexes them from zero; the change of index by one is immaterial to
asymptotic equivalence, so the statement is faithful to the source. -/
theorem nth_prime_isEquivalent_nat_mul_log :
    (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ)) ~[atTop] (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

/-- Exercise 5.5.3 (2): conditional ratio reading of `pₙ ∼ n log n`. Given eventual
nonvanishing of the comparison function `n log n`, the ratio `pₙ / (n log n)` tends to `1`; this
is the `→` direction of `Asymptotics.isEquivalent_iff_tendsto_one` applied to
`nth_prime_isEquivalent_nat_mul_log`, which supplies the hypothesis `hden`. The source does not
assert this limit unconditionally, so `hden` is an explicit side condition. -/
theorem nth_prime_tendsto_ratio (hden : ∀ᶠ n in atTop, (n : ℝ) * Real.log n ≠ 0) :
    Tendsto (fun n : ℕ ↦ ((nth Nat.Prime n : ℕ) : ℝ) / ((n : ℝ) * Real.log n))
      atTop (𝓝 1) :=
  sorry

-- Exercise 5.5.3 (3): the two one-sided `O` readings of `pₙ ∼ n log n` are owned by the
-- reusable foundation `Ch5.Exercise_5_1_1_NthPrime`; they are reused here rather than redeclared.
#check Nat.nth_prime_isBigO_nat_mul_log
#check Nat.nth_prime_isBigO_of_nat_mul_log

theorem nth_prime_oneIndexed_isEquivalent_nat_mul_log :
    (fun n : ℕ ↦ (nth Nat.Prime (n - 1) : ℝ)) ~[atTop]
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) := by
  sorry

end Nat
