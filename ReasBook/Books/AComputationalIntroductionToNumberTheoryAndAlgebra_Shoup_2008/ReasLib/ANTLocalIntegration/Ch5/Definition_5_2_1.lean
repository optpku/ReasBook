/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Definition_5_2_1_Pi
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Definition_3_2_2

/-!
# Definition 5.2.1: Bertrand's postulate and the `Ω(m / log m)` strengthening

Source (Shoup, §5.2). Bertrand's postulate is the assertion that for every positive integer `m`
there exists a prime between `m` and `2 * m`. The source states it as the opening of the section,
and immediately announces the stronger result proved later (Theorem 5.8): there is at least one
prime between `m` and `2 * m`, and moreover the number of such primes is `Ω(m / log m)`.

The existence half is exactly the assertion of mathlib's `Nat.exists_prime_lt_and_le_two_mul`
(`∀ n, n ≠ 0 → ∃ p, Prime p ∧ n < p ∧ p ≤ 2 * n`), recorded here as the main
source-labeled entry `Nat.bertrand_postulate`. The count of primes in `(m, 2 * m]` is the
concrete datum `Nat.primeCountBetween`, owned with its extensional and `Nat.primeCounting`
readings by the
foundation module `Ch5.Definition_5_2_1_Pi`; the stronger counting claim is the order statement
`Nat.primeCountBetween_isBigOmega`, phrased with the chapter's own `Ω` owner
`Asymptotics.IsBigOmega` of Definition 3.2.2. The companion `Nat.primeCountBetween_isBigO` records
the equivalent `O`-direction view via `Asymptotics.isBigOmega_iff_isBigO`.

The item's main labeled entry is `Nat.bertrand_postulate` ((1) below); the remaining three
declarations are unlabeled companions exposing the interval-count reading, the announced `Ω`
strengthening, and its `O`-direction view.
-/

open Filter Asymptotics

namespace Nat

@[expose] public section

/-- Definition 5.2.1 (1) (Bertrand's postulate, existence half): for every positive integer `m`
there exists a prime between `m` and `2 * m`, i.e. a prime `p` with `m < p ≤ 2 * m`. This is the
assertion of mathlib's `Nat.exists_prime_lt_and_le_two_mul`, stated here with the source's
hypothesis that `m` be a positive integer. -/
theorem bertrand_postulate (m : ℕ) (hm : 0 < m) : ∃ p, p.Prime ∧ m < p ∧ p ≤ 2 * m :=
  sorry

/-- Interval-count reading of Bertrand's postulate (Definition 5.2.1): the interval
`(m, 2 * m]` contains at least one prime for every positive integer `m`, so the interval prime
count `Nat.primeCountBetween m` is positive. This is the `Nat.primeCountBetween` reading of
`Nat.bertrand_postulate`. -/
theorem bertrand_primeCountBetween_pos (m : ℕ) (hm : 0 < m) : 0 < primeCountBetween m :=
  sorry

/-- Stronger counting claim announced in Section 5.2 (Definition 5.2.1): the number of primes
between `m` and `2 * m` is `Ω(m / log m)`, i.e. `c * (m / log m) ≤ primeCountBetweenReal m` for
some positive constant `c` and all sufficiently large `m`. This is the source's stronger claim
(announced in Shoup §5.2 and proved as Theorem 5.8, §5.8), phrased with the chapter's `Ω` owner
`Asymptotics.IsBigOmega` of Definition 3.2.2. -/
theorem primeCountBetween_isBigOmega :
    IsBigOmega atTop (fun m : ℕ ↦ primeCountBetweenReal m)
      (fun m : ℕ ↦ (m : ℝ) / Real.log m) :=
  sorry

/-- `O`-direction view of the Section 5.2 counting claim (Definition 5.2.1): equivalently the
comparison function `m / log m` is `O[atTop]` of the interval prime count, i.e.
`(fun m ↦ (m : ℝ) / log m) =O[atTop] (fun m ↦ primeCountBetweenReal m)`. This is the
`Asymptotics.isBigOmega_iff_isBigO` view of `Nat.primeCountBetween_isBigOmega`, the direction
downstream asymptotic composition consumes. -/
theorem primeCountBetween_isBigO :
    (fun m : ℕ ↦ (m : ℝ) / Real.log m) =O[atTop] (fun m : ℕ ↦ primeCountBetweenReal m) :=
  sorry

end

end Nat

-- Definition 5.2.1: the canonical owners identified by the source's setup.
-- `Nat.exists_prime_lt_and_le_two_mul` is the existence half of Bertrand's postulate,
-- `Nat.primeCounting` and `Nat.primesLE` the canonical prime counters underlying the interval
-- count, and `Asymptotics.IsBigOmega` the chapter's `Ω` owner used for the
-- `Ω(m / log m)` strengthening.
#check @Nat.exists_prime_lt_and_le_two_mul
#check Nat.primeCounting
#check Nat.primesLE
#check Asymptotics.IsBigOmega
#check Nat.primeCountBetween
#check Nat.primeCountBetweenReal
