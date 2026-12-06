/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Definition 2.11.4: the Möbius function

The source defines the Möbius function `μ` on positive integers: if
`n = p₁ ^ e₁ ⋯ p_r ^ e_r` is the prime factorization of `n`, then
`μ n = 0` if `e_i > 1` for some `i`, and `μ n = (-1) ^ r` otherwise; in other words,
`μ n = 0` if `n` is not square-free, and `μ n = (-1) ^ r` otherwise, where `r` is the
number of distinct primes dividing `n`.

Mathlib already owns exactly this function as `ArithmeticFunction.moebius : ArithmeticFunction ℤ`,
defined by `μ n = if Squarefree n then (-1) ^ cardFactors n else 0`, with `cardFactors` counting the
distinct prime divisors of `n`. The labeled entry below is therefore a canonical-reuse `#check`
block: the first `#check` records the owner, and the following checks record the two source clauses
(not square-free gives `0`; square-free gives `(-1) ^ r`) together with the prime-power case.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.Moebius

/-
Definition 2.11.4: the Möbius function `μ` on positive integers, canonically owned by mathlib as
`ArithmeticFunction.moebius : ArithmeticFunction ℤ` with
`μ n = if Squarefree n then (-1) ^ cardFactors n else 0`; hence `μ n = 0` when `n` is not
square-free and `μ n = (-1) ^ r` otherwise, where `r = cardFactors n` is the number of distinct
primes dividing `n`.
-/
#check ArithmeticFunction.moebius

-- Definition 2.11.4, second clause: square-free `n` gives `μ n = (-1) ^ r`.
#check ArithmeticFunction.moebius_apply_of_squarefree

-- Definition 2.11.4, first clause: non-square-free `n` gives `μ n = 0`.
#check ArithmeticFunction.moebius_eq_zero_of_not_squarefree

-- Definition 2.11.4, prime-power case: `μ (p ^ k) = -1` for `k = 1` and `0` for `k ≥ 2`.
#check ArithmeticFunction.moebius_apply_prime_pow

-- The counting datum `r` in the source is `cardFactors n`.
#check ArithmeticFunction.cardFactors
