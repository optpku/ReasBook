/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ChapterOnePrimeFactorization

/-!
# Proposition 1.1.2: unique signed prime factorization of the integers

The source states the fundamental theorem of arithmetic: every non-zero integer `n` can be
expressed as `n = ±p₁ ^ e₁ ⋯ pᵣ ^ eᵣ`, where `p₁, …, pᵣ` are distinct primes and
`e₁, …, eᵣ` are positive integers, and moreover this expression is unique up to a reordering of
the primes. If `n = ±1` then `r = 0`, the empty product being `1`.

The canonical owner of this content in mathlib is `Nat.factorization`, the finitely supported
function sending each prime to its multiplicity in a natural number. The integral form is
recovered from the absolute value through `Int.sign_mul_natAbs` and
`Nat.prod_factorization_pow_eq_self`, while "up to a reordering of the primes" is the injectivity
of `Nat.factorization` on the non-zero naturals (`Nat.factorization_inj`). The declarations below
record the integral form of these facts with the source's data made explicit: the primes are the
members of the finite support of `n.natAbs.factorization` (hence pairwise distinct), and the
exponents are the values `n.natAbs.factorization p`.
-/

public section

#check Int.signedPrimeFactors
#check Int.primePowerPairs
#check Int.canonicalPrimePowerPairs

-- The displayed form with `n.natAbs.factorization.support` is the same set by
-- `Nat.support_factorization`.
#check Int.signedPrimePowerProd

-- Proposition 1.1.2 (1)
#check Int.signedPrimeFactorization_eq

#check Int.signedPrimeFactors_prime
#check Int.signedPrimeFactors_pos

-- Proposition 1.1.2 (2)
#check Int.signedPrimeFactorization_unique

#check Int.signedPrimeFactorization_unique_pair

-- Canonical mathlib facts underlying the integral form of the theorem: the product of the prime
-- powers of a non-zero natural number rebuilds it, `Nat.factorization` is injective on non-zero
-- naturals, and the sign/absolute-value decomposition of an integer is `Int.sign_mul_natAbs`.
#check @Nat.prod_factorization_pow_eq_self
#check @Nat.factorization_inj
#check @Nat.eq_of_factorization_eq
#check @Nat.support_factorization
#check @Nat.prime_of_mem_primeFactors
#check @Nat.pos_of_mem_primeFactors
#check @Int.sign_mul_natAbs

end
