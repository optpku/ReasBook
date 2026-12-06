/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Exercise_2_11_7_SquarefreeSum
public import Mathlib.Algebra.Ring.Defs

/-!
# Exercise 2.11.7 (source Exercise 2.52): a Möbius-weighted divisor sum

Source (Shoup, Exercise 2.52, §2.9 "Summations over divisors"): show that if `f` is a
multiplicative arithmetic function and `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ` is the prime factorization of `n`,
then

  `∑_{d ∣ n} μ(d) ^ 2 * f(d) = (1 + f(p₁)) ⋯ (1 + f(pᵣ))`.

Translation dictionary: an arithmetic function with values in `R` is `ArithmeticFunction R` (a
function `ℕ → R` vanishing at `0`), the Möbius function is `μ : ArithmeticFunction ℤ`, its value in
`R` is `algebraMap ℤ R (μ d)` (so `R` carries both a `CommSemiring` and an `Algebra ℤ` structure),
"multiplicative" is `ArithmeticFunction.IsMultiplicative`, "`d ∣ n`" ranges over `n.divisors`, and
the source's product `(1 + f(p₁)) ⋯ (1 + f(pᵣ))` over the distinct primes `pᵢ` is
`∏ p ∈ n.primeFactors, (1 + f p)`.

The source writes the exponents `eᵢ` only to name the primes; both sides depend on the primes alone.
The factor `μ(d) ^ 2` kills precisely the non-square-free divisors, so the left-hand side is the sum
of `f` over the square-free divisors of `n`; this carrier, its apply equation, and its transport to
`∏ p ∈ n.primeFactors, (1 + f p)` live in `Ch2.Exercise_2_11_7_SquarefreeSum`.
-/

public section

open Finset Nat ArithmeticFunction
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-- Exercise 2.11.7 (1): for a multiplicative arithmetic function `f` with values in `R` and every
nonzero natural number `n` with prime factorization `n = p₁ ^ e₁ ⋯ pᵣ ^ eᵣ`, the Möbius-weighted
divisor sum `∑ d ∈ n.divisors, μ d ^ 2 * f d` equals the product
`∏ p ∈ n.primeFactors, (1 + f p)` over the distinct primes dividing `n`. The side condition `n ≠ 0`
is what makes a prime factorization available; at `n = 0` both the divisor sum and the explicit
prime-factor product are empty. -/
theorem mobius_sq_mul_sum_divisors_eq_prod_primeFactors {R : Type u} [CommSemiring R]
    [Algebra ℤ R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors, (algebraMap ℤ R (μ d) : R) ^ 2 * f d =
      ∏ p ∈ n.primeFactors, (1 + f p) :=
  sorry

/-- Exercise 2.11.7 (2): square-free specialization. When `n` is square-free, the Möbius-weighted
divisor sum `∑ d ∈ n.divisors, μ d ^ 2 * f d` collapses to the unrestricted divisor sum
`∑ d ∈ n.divisors, f d`. -/
theorem mobius_sq_mul_sum_divisors_eq_sum_divisors_of_squarefree {R : Type u} [CommSemiring R]
    [Algebra ℤ R] (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ}
    (hn : Squarefree n) :
    ∑ d ∈ n.divisors, (algebraMap ℤ R (μ d) : R) ^ 2 * f d = ∑ d ∈ n.divisors, f d :=
  sorry

end ArithmeticFunction

-- Canonical mathlib owners underlying Exercise 2.11.7: the Möbius function, multiplicativity,
-- the prime-factor product, and the square-free divisor-sum carrier of this item.
#check ArithmeticFunction.moebius
#check ArithmeticFunction.IsMultiplicative
#check ArithmeticFunction.IsMultiplicative.prodPrimeFactors_one_add_of_squarefree
#check ArithmeticFunction.squarefreeDivisorProduct
#check ArithmeticFunction.squarefreeDivisorProduct_eq_prodPrimeFactors_add
#check ArithmeticFunction.mobius_sq_mul_sum_divisors_eq_prod_primeFactors
#check ArithmeticFunction.mobius_sq_mul_sum_divisors_eq_sum_divisors_of_squarefree

end
