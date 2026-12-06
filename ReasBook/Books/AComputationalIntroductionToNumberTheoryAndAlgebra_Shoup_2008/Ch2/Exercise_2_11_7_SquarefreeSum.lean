/-
Authors: Yankun Wang
-/

module

public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Data.Nat.Squarefree

/-!
# Sums of an arithmetic function over square-free divisors

For an arithmetic function `f`, `ArithmeticFunction.squarefreeDivisorProduct f` is the arithmetic
function whose value at `n` is the sum of `f d` over the square-free divisors `d` of `n`. Since
`μ d ^ 2` is the indicator of `Squarefree d`, this is the carrier behind the source identity
`∑ d ∈ n.divisors, μ d ^ 2 * f d = ∏ p ∈ n.primeFactors, (1 + f p)` for multiplicative `f`.
-/

public section

open Finset Nat
open scoped ArithmeticFunction.Moebius

namespace ArithmeticFunction

/-- `squarefreeDivisorProduct f` is the arithmetic function whose value at positive `n` is
`∑ d ∈ n.divisors with Squarefree d, f d`, the sum of `f` over the square-free divisors of `n`,
and whose value at `0` is `0`. -/
def squarefreeDivisorProduct {R : Type u} [CommSemiring R] (f : ArithmeticFunction R) :
    ArithmeticFunction R where
  toFun n := if n = 0 then 0 else ∑ d ∈ n.divisors with Squarefree d, f d
  map_zero' := by
    simp

/-- The defining equation of `squarefreeDivisorProduct`: its value at positive `n` is the sum of `f`
over the square-free divisors of `n`, and its value at `0` is `0`. -/
theorem squarefreeDivisorProduct_apply_eq_sum {R : Type u} [CommSemiring R]
    (f : ArithmeticFunction R) (n : ℕ) :
    squarefreeDivisorProduct f n = if n = 0 then 0 else ∑ d ∈ n.divisors with Squarefree d, f d :=
  sorry

/-- For a multiplicative `f`, the square-free divisor sum of `f` at `n` equals the product
`∏ p ∈ n.primeFactors, (1 + f p)` over the distinct primes dividing `n`. -/
theorem squarefreeDivisorProduct_eq_prodPrimeFactors_add {R : Type u} [CommSemiring R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) (n : ℕ) :
    squarefreeDivisorProduct f n = ∏ p ∈ n.primeFactors, (1 + f p) :=
  sorry

/-- On square-free input, the square-free divisor sum of `f` is the full divisor sum of `f`. -/
theorem squarefreeDivisorProduct_eq_sum_divisors_of_squarefree {R : Type u} [CommSemiring R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ} (hn : Squarefree n) :
    squarefreeDivisorProduct f n = ∑ d ∈ n.divisors, f d :=
  sorry

end ArithmeticFunction

end
