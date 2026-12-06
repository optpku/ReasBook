/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ArithmeticFunction.SquarefreeTotientSum

/-!
# Exercise 2.11.6 (source Exercise 2.53): square-free numbers via a Möbius–totient divisor sum

Source (Shoup, Exercise 2.53, §2.9 "Summations over divisors"): a positive `n` is
square-free if and only if

  `∑_{d ∣ n} μ(d) ^ 2 * φ(d) = n`.

Translation: `d ∣ n` ranges over `n.divisors`, `μ` is `ArithmeticFunction.moebius`, `φ` is
`Nat.totient`, and the sum is taken in `ℤ` via a cast, so the identity reads as a numerical
equality. Since `μ(d) ^ 2` is the square-free indicator (`ArithmeticFunction.moebius_sq`), the
left-hand side is the sum of `φ` over the square-free divisors of `n`; by `Nat.sum_totient` this
equals `n` exactly when every divisor of `n` is square-free.

The reusable statements live in `ReasLib.NumberTheory.ArithmeticFunction.SquarefreeTotientSum`;
this file records the source bridge and the canonical mathlib API they rest on.
-/

public section

open Finset
open scoped ArithmeticFunction.Moebius

/-
Exercise 2.11.6: a positive natural number `n` is square-free if and only if
`∑_{d ∣ n} μ(d) ^ 2 * φ(d) = n`.
-/
#check (ArithmeticFunction.mobius_sq_mul_totient_sum_eq_iff_squarefree :
  ∀ n : ℕ, 0 < n → ((∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n ↔ Squarefree n))

/-
Exercise 2.11.6, forward direction: if `n` is square-free, then
`∑_{d ∣ n} μ(d) ^ 2 * φ(d) = n`.
-/
#check (ArithmeticFunction.mobius_sq_mul_totient_sum_eq_of_squarefree :
  ∀ {n : ℕ}, Squarefree n → (∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n)

/-
Exercise 2.11.6, reverse direction: if `0 < n` and `∑_{d ∣ n} μ(d) ^ 2 * φ(d) = n`, then `n` is
square-free.
-/
#check (ArithmeticFunction.squarefree_of_mobius_sq_mul_totient_sum_eq :
  ∀ {n : ℕ}, 0 < n → (∑ d ∈ n.divisors, (μ d) ^ 2 * (d.totient : ℤ)) = n → Squarefree n)

-- Canonical mathlib owners underlying Exercise 2.11.6.
#check ArithmeticFunction.moebius
#check ArithmeticFunction.moebius_sq
#check Nat.totient
#check Nat.sum_totient

end
