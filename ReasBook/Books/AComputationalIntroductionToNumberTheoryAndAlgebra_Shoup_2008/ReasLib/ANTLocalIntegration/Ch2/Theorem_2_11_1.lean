/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch2.Definition_2_11_5
public import Mathlib.Data.Nat.Factorization.Basic

/-!
# Multiplicative arithmetic functions on prime-power factorizations

Source: Shoup, §2.9 "Summations over divisors", Theorem 2.37 (pipeline item Theorem 2.11.1).
-/

public section

open Finset Nat ArithmeticFunction

namespace ArithmeticFunction.IsMultiplicative

/-- Theorem 2.11.1 (book Theorem 2.37). If `f` is a multiplicative arithmetic function and
`n = p₁ ^ e₁ ⋯ p_r ^ e_r` is the prime factorization of `n`, then
`f n = f (p₁ ^ e₁) ⋯ f (p_r ^ e_r)`. The distinct primes are `n.primeFactors` and each
exponent `eᵢ` is `n.factorization pᵢ`. -/
theorem mul_eq_prod_primeFactors_pow {R : Type u} [CommMonoidWithZero R]
    (f : ArithmeticFunction R) (hf : f.IsMultiplicative) {n : ℕ} (hn : n ≠ 0) :
    f n = ∏ p ∈ n.primeFactors, f (p ^ n.factorization p) := sorry

end ArithmeticFunction.IsMultiplicative

#check @ArithmeticFunction.IsMultiplicative.multiplicative_factorization
#check @Nat.prod_factorization_eq_prod_primeFactors
#check @ArithmeticFunction.IsMultiplicative.mul_eq_prod_primeFactors_pow

end
