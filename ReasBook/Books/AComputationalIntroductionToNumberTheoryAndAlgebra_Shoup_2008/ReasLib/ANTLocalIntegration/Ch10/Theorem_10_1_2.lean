/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_1_2_Carmichael

/-!
# Theorem 10.1.2 (source §10.2): structure of Carmichael numbers

Source (Shoup §10.2): *"Every Carmichael number `n` is of the form `n = p₁ ⋯ pᵣ`, where the `pᵢ`
are distinct primes, `r ≥ 3`, and `(pᵢ - 1) ∣ (n - 1)` for `i = 1, …, r`."*

The unordered product `p₁ ⋯ pᵣ` is the canonical `Finset` product `∏ p ∈ n.primeFactors, p` over the
distinct prime divisors; `r` is its cardinality `n.primeFactors.card`; "distinct primes" is the
prime-factorization statement `n.factorization p = 1`. The atomic reusable lemmas are owned by
`Ch10.Theorem_10_1_2_Carmichael`; this file carries the verbatim labelled conjunction.
-/

@[expose] public section

namespace Ch10

/-- Theorem 10.1.2. Every Carmichael number `n` is the product `∏ p ∈ n.primeFactors, p` of its
distinct prime divisors; each such `p` is prime, occurs to multiplicity one
(`n.factorization p = 1`), satisfies `p - 1 ∣ n - 1`, and there are at least three of them
(`3 ≤ n.primeFactors.card`). -/
theorem carmichael_primeFactors_isSquarefree_three_le_and_dvd_sub_one (n : ℕ) (h : IsCarmichael n) :
    n = ∏ p ∈ n.primeFactors, p ∧
      (∀ p ∈ n.primeFactors, p.Prime) ∧
      (∀ p ∈ n.primeFactors, n.factorization p = 1) ∧
      (∀ p ∈ n.primeFactors, p - 1 ∣ n - 1) ∧
      3 ≤ n.primeFactors.card :=
  by
    refine ⟨IsCarmichael.eq_prod_primeFactors n h, fun p hp => Nat.prime_of_mem_primeFactors hp, ?_, ?_,
      IsCarmichael.three_le_primeFactors_card n h⟩
    · intro p hp
      exact h.prime_factorization_eq_one (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)
    · intro p hp
      exact h.prime_divisor_dvd_sub_one (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

end Ch10
