/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Zeta

/-!
# Exercise 2.11.4 (Shoup, Exercise 2.49): divisor-count identities for `τ`

Source (Shoup, Exercise 2.49): let `τ n` be the number of positive divisors of `n`. Show that

(a) `τ` is a multiplicative function;
(b) `τ n = ∏_{i=1}^{r} (e_i + 1)`, where `n = p_1^{e_1} ⋯ p_r^{e_r}` is the prime factorization of
`n`;
(c) `∑_{d ∣ n} μ d * τ (n / d) = 1`;
(d) `∑_{d ∣ n} μ d * τ d = (-1)^r`, where `n = p_1^{e_1} ⋯ p_r^{e_r}` is the prime factorization
of `n`.

Translation dictionary: `τ n` is the divisor count `n.divisors.card`, which is the value of the
canonical arithmetic function `ArithmeticFunction.sigma 0` (`ArithmeticFunction.sigma_zero_apply`);
the function `τ` itself is therefore `ArithmeticFunction.sigma 0`. The prime factorization is
recorded by `n.primeFactors` (the set of `r` distinct primes) and `n.factorization p` (the
prime exponent `e_i`), so clause (b) is `n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1)`, the
existing theorem `Nat.card_divisors`. The source's `r` is the number of *distinct* prime divisors,
`n.primeFactors.card` — not `ArithmeticFunction.cardFactors`, which counts prime factors with
multiplicity. `μ` is `ArithmeticFunction.moebius : ArithmeticFunction ℤ`, and the sums in (c) and (d)
are taken in `ℤ`, over the divisors `n.divisors`, with the source's `d ∣ n` read as `d ∈ n.divisors`
for positive `n`.

Clause (a) is stated for `ArithmeticFunction.sigma 0` since multiplicativity is the canonical
`ArithmeticFunction.IsMultiplicative` predicate on arithmetic functions; clauses (b)–(d) state the
numeric identities for `n.divisors.card`. Statements only; every proof body is `:= sorry`.
-/

public section

open ArithmeticFunction Finset
open scoped ArithmeticFunction.Moebius ArithmeticFunction.sigma

/-- Exercise 2.11.4 (1) (Shoup, Exercise 2.49 (a)): the divisor-count function `τ` is
multiplicative. `τ` is formalized as the canonical arithmetic function
`ArithmeticFunction.sigma 0`, whose value at `n` is `n.divisors.card`
(`ArithmeticFunction.sigma_zero_apply`); multiplicativity is
`ArithmeticFunction.IsMultiplicative`. -/
theorem divisorCount_isMultiplicative : IsMultiplicative (σ 0) :=
  sorry

/-- Exercise 2.11.4 (2) (Shoup, Exercise 2.49 (b)): if `n ≠ 0` has prime factorization
`n = ∏ p ∈ n.primeFactors, p ^ n.factorization p`, then
`τ n = ∏ p ∈ n.primeFactors, (n.factorization p + 1)`, i.e. `∏_{i=1}^{r} (e_i + 1)`, where `τ n`
is the divisor count `n.divisors.card` and `n.primeFactors` are the `r` distinct primes. -/
theorem divisorCount_eq_prod_factorization_add_one {n : ℕ} (hn : n ≠ 0) :
    n.divisors.card = ∏ p ∈ n.primeFactors, (n.factorization p + 1) :=
  sorry

/-- Exercise 2.11.4 (3) (Shoup, Exercise 2.49 (c)): for positive `n`,
`∑ d ∈ n.divisors, μ d * τ (n / d) = 1`, where `τ (n / d) = (n / d).divisors.card` is the number of
positive divisors of `n / d` and the sum is taken in `ℤ` with the integer Möbius function `μ`. -/
theorem sum_divisors_moebius_mul_divisorCount_div {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, μ d * ((n / d).divisors.card : ℤ) = 1 :=
  sorry

/-- Exercise 2.11.4 (4) (Shoup, Exercise 2.49 (d)): for positive `n`,
`∑ d ∈ n.divisors, μ d * τ d = (-1)^r`, where `τ d = d.divisors.card` is the number of positive
divisors of `d`, the sum is taken in `ℤ` with the integer Möbius function `μ`, and `r` is the number
of *distinct* prime divisors of `n`, formalized as `n.primeFactors.card`. -/
theorem sum_divisors_moebius_mul_divisorCount {n : ℕ} (hn : 0 < n) :
    ∑ d ∈ n.divisors, μ d * (d.divisors.card : ℤ) = (-1) ^ n.primeFactors.card :=
  sorry

end
