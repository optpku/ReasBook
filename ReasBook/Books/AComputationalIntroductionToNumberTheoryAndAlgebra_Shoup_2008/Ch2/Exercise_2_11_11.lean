/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Totient
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Exercise 2.11.11 (source Exercise 2.57): deriving Theorem 2.11 from Theorem 2.40

The source exercise asks, using Möbius inversion, to directly derive Theorem 2.11,
the Euler-totient product formula `φ n = ∏ p ^ (e p - 1) * (p - 1)` over the prime
factorization of `n`, from Theorem 2.40, the divisor-sum identity
`∑ d ∈ n.divisors, φ d = n`. Theorem 2.11 is project Theorem 2.6.3 and Theorem 2.40 is
project Theorem 2.11.4.

Every ingredient is already canonical in Mathlib:

- Theorem 2.40 is `Nat.sum_totient`;
- the Möbius-inversion step is `ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq`,
  applied to `φ` and the identity map `n ↦ n` (over `ℤ`);
- the conclusions are `Nat.totient_eq_prod_factorization` (multiplicative form) and
  `Nat.totient_eq_mul_prod_factors` (rational form).

The derivation itself is proof content; the labeled entries below only name the owners.
-/

public section

open scoped ArithmeticFunction.Moebius

/- Exercise 2.11.11: using Möbius inversion directly derive Theorem 2.11 from
Theorem 2.40. The check block records the hypothesis owner, the inversion interface at
`f = φ` and `g = n ↦ n` over `ℤ`, the Möbius function, and both conclusions. -/

#check @Nat.sum_totient
#check (@ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq ℤ _
  (fun d : ℕ ↦ (d.totient : ℤ)) (fun m : ℕ ↦ (m : ℤ)))
#check @ArithmeticFunction.moebius
#check @Nat.totient_eq_prod_factorization
#check @Nat.totient_eq_mul_prod_factors
