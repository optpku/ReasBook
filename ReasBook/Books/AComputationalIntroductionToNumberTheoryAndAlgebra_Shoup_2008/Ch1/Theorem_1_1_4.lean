/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.GCD
public import Mathlib.Data.Multiset.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.PrimeFin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.NumberTheory.ChapterOnePrimeFactorization

/-!
# Theorem 1.1.4: the fundamental theorem of arithmetic

The source states the fundamental theorem of arithmetic: every non-zero integer `n` can be
expressed as

`n = ± p₁ ^ e₁ ⋯ pᵣ ^ eᵣ`,

where `p₁, …, pᵣ` are distinct primes and `e₁, …, eᵣ` are positive integers. Moreover this
expression is unique, up to a reordering of the primes. The source notes that if `n = ±1` then
`r = 0` and the empty product is `1`.

The canonical owner of this content in mathlib is `Nat.factorization`, the finitely supported
function sending each prime to its multiplicity in a natural number. The integral form is the
signed product
`n = n.sign * ∏ p ∈ (Nat.factorization n.natAbs).support, (p : ℤ) ^ Nat.factorization n.natAbs p`
of `Nat.prod_factorization_pow_eq_self`, whose prime bases are pairwise distinct because they are
the members of a finite set and whose exponents are positive; uniqueness up to a reordering of the
primes is the injectivity of `Nat.factorization` on non-zero naturals. The declarations below make
the source's data explicit in that canonical framework.
-/

public section

#check Int.eq_sign_mul_prod_factorization_support
#check Int.eq_of_sign_mul_prod_prime_powers
#check Int.natAbs_factorization_support_eq_empty_iff

-- Canonical mathlib facts underlying the integral form of the theorem: the product of the prime
-- powers of a non-zero natural number rebuilds it, `Nat.factorization` is injective on non-zero
-- naturals, its support is `Nat.primeFactors`, and the sign/absolute-value decomposition of an
-- integer is `Int.sign_mul_natAbs`.
#check Nat.prod_factorization_pow_eq_self
#check Nat.prod_pow_factorization_eq_self
#check Nat.factorization_inj
#check Nat.eq_of_factorization_eq
#check Nat.support_factorization
#check Nat.mem_primeFactors
#check Nat.prime_of_mem_primeFactors
#check Nat.pos_of_mem_primeFactors
#check Int.sign_mul_natAbs

end
