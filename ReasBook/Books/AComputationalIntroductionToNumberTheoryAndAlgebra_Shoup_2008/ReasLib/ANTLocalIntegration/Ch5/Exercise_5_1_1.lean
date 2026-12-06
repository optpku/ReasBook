/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_1_NthPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_1_1_PrimeCounting

/-!
# Exercise 5.1.1: the `n`th prime is `Θ(n log n)`

Source (Shoup, §5.1, Exercise 5.1): for each positive integer `n`, let `pₙ` denote the
`n`th prime; show that `pₙ = Θ(n log n)`.

This is the source-facing entry. The book's `pₙ` is the canonical `n`th prime
`Nat.nth Nat.Prime n` and the book's `Θ` is mathlib's `Asymptotics.IsTheta`, so the
assertion is owned by the reusable foundation module `Ch5.Exercise_5_1_1_NthPrime` as
`Nat.nth_prime_isTheta_nat_mul_log`. The inverse, prime-counting reading
`π(pₙ) = Θ(pₙ / log pₙ)` lives beside it in `Ch5.Exercise_5_1_1_PrimeCounting`.

The labeled `#check` block records the canonical owners, and the labeled theorem
`Nat.nth_prime_isTheta_nat_mul_log'` restates the source claim flat in this file, over the
book's positive-index prime `p(n) = Nat.nth Nat.Prime (n - 1)`, so the assertion is visible
and consumable directly from the source-facing entry.
-/

@[expose] public section

open Filter Real

namespace Nat

-- Exercise 5.1.1: the canonical owners identified by the source. The book's `pₙ` is mathlib's
-- `Nat.nth Nat.Prime n` and the book's `Θ` is `Asymptotics.IsTheta`; the nth-prime order, its two
-- one-sided halves and their explicit-constant form live in `Ch5.Exercise_5_1_1_NthPrime`, and the
-- inverse `π` reading lives in `Ch5.Exercise_5_1_1_PrimeCounting`. No alias is introduced here.
#check Nat.nth_prime_isTheta_nat_mul_log
#check Nat.nth_prime_isBigO_nat_mul_log
#check Nat.nth_prime_isBigO_of_nat_mul_log
#check Nat.nth_prime_le_const_mul_nat_mul_log
#check Nat.primeCountingReal_nth_prime_eq

open Asymptotics

/-- Exercise 5.1.1 (1): for each positive integer `n`, the `n`th prime `pₙ` satisfies
`pₙ = Θ(n log n)`. The book indexes primes by the positive integers, so its `pₙ` is the book's
`n`-th prime `Nat.nth Nat.Prime (n - 1)`, compared along `atTop` against `n log n`. This restates
the reusable foundation `Nat.nth_prime_isTheta_nat_mul_log` over the book's own indexing. -/
theorem nth_prime_isTheta_nat_mul_log' :
    IsTheta atTop (fun n : ℕ ↦ ((nth Nat.Prime (n - 1) : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

/-- Exercise 5.1.1 (2), upper-order half: the `n`th prime is `O(n log n)`, i.e. `pₙ ≤ C · n log n` for
some constant `C` and all sufficiently large `n`, again over the book's positive indexing. -/
theorem nth_prime_isBigO_nat_mul_log' :
    IsBigO atTop (fun n : ℕ ↦ ((nth Nat.Prime (n - 1) : ℕ) : ℝ))
      (fun n : ℕ ↦ (n : ℝ) * Real.log n) :=
  sorry

/-- Exercise 5.1.1 (3), lower-order half: `n log n` is `O(pₙ)`, the direction asserting that the `n`th
prime is not asymptotically smaller than `n log n`, over the book's positive indexing. -/
theorem nth_prime_isBigO_of_nat_mul_log' :
    IsBigO atTop (fun n : ℕ ↦ (n : ℝ) * Real.log n)
      (fun n : ℕ ↦ ((nth Nat.Prime (n - 1) : ℕ) : ℝ)) :=
  sorry

end Nat
