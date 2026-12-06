/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Nat.Squarefree
public import Mathlib.Data.Int.Associated

/-!
# Exercise 1.2.8 (printed as Exercise 1.15): square-free integers

An integer `a` is called *square-free* if it is not divisible by the square of any integer greater
than `1`. The source asks to show:

* (a) `a` is square-free if and only if `a = ± p₁ ⋯ pᵣ`, where the `pᵢ` are distinct primes;
* (b) every positive integer `n` can be expressed uniquely as `n = a b ^ 2`, where `a` and `b` are
  positive integers and `a` is square-free.

The canonical owner of the predicate is `Squarefree`, with the integer/`ℕ` bridges
`Int.squarefree_natAbs` and `Int.squarefree_natCast`, and the source's own wording is captured by
`Nat.squarefree_iff_prime_squarefree`. The product presentation `± p₁ ⋯ pᵣ` is stated below as a
`signed Finset` product `∏ p ∈ s, (p : ℤ)` over a `Finset ℕ` of primes, where the source's
"distinct" is exactly the absence of duplicates in a `Finset`. Part (b) reuses mathlib's existence
lemma `Nat.sq_mul_squarefree_of_pos` and adds the uniqueness clause that mathlib does not bundle.
-/

public section

namespace Int

/-- Exercise 1.2.8 (1): an integer `a` is square-free (not divisible by the square of any integer
greater than `1`, i.e. `Squarefree a`) if and only if `a = ± p₁ ⋯ pᵣ`, where the `pᵢ` are distinct
primes. The signed product `± p₁ ⋯ pᵣ` is encoded as `∏ p ∈ s, (p : ℤ)` for a `Finset ℕ` of
primes `s`, the sign being recorded by the disjunction
`a = ∏ p ∈ s, (p : ℤ) ∨ a = -∏ p ∈ s, (p : ℤ)`; "distinct" is the absence of duplicates in
the `Finset`. -/
theorem squarefree_iff_prime_prod_of_sign (a : ℤ) :
    Squarefree a ↔
      ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧
        (a = ∏ p ∈ s, (p : ℤ) ∨ a = -∏ p ∈ s, (p : ℤ)) :=
  sorry

/-- Exercise 1.2.8 (2), principal branch: for a positive integer `a`, square-freeness is equivalent
to being the (unsigned) product `p₁ ⋯ pᵣ = ∏ p ∈ s, (p : ℤ)` of a `Finset ℕ` of distinct primes.
This is the source's `a = p₁ ⋯ pᵣ` reading, the sign of the general statement being handled by
`Int.squarefree_iff_prime_prod_of_sign`. -/
theorem squarefree_iff_prime_prod {a : ℤ} (ha : 0 ≤ a) :
    Squarefree a ↔ ∃ s : Finset ℕ, (∀ p ∈ s, Nat.Prime p) ∧ a = ∏ p ∈ s, (p : ℤ) :=
  sorry

end Int

namespace Nat

/-- Exercise 1.2.8 (3): every positive integer `n` can be expressed uniquely as `n = a b ^ 2`,
where `a` and `b` are positive integers and `a` is square-free. Existence is mathlib's
`Nat.sq_mul_squarefree_of_pos` (recorded as `Nat.exists_sq_mul_squarefree_of_pos`); the labeled
content here is the uniqueness of the pair `(a, b)`, packaged as
`∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ^ 2 = n ∧ Squarefree p.1`. -/
theorem existsUnique_sq_mul_squarefree_of_pos {n : ℕ} (hn : 0 < n) :
    ∃! p : ℕ × ℕ, 0 < p.1 ∧ 0 < p.2 ∧ p.1 * p.2 ^ 2 = n ∧ Squarefree p.1 :=
  sorry

/-- Exercise 1.2.8 (4): every positive integer `n` can be expressed as `n = a b ^ 2`, where `a` and
`b` are positive integers and `a` is square-free. This is the existence half of the source's
clause (b), recorded here as an atomic statement over the plain existential `∃`; it is mathlib's
canonical `Nat.sq_mul_squarefree_of_pos`. -/
theorem exists_sq_mul_squarefree_of_pos {n : ℕ} (hn : 0 < n) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b ^ 2 = n ∧ Squarefree a :=
  sorry

end Nat

end

-- Canonical mathlib API underlying the exercise: the `Squarefree` owner and its integer/`ℕ`
-- bridges, the source's own "not divisible by a square" wording (with `x * x ∣ n` in place of
-- `x ^ 2 ∣ n`), the exponent and prime-factor-list characterizations, the two product
-- ↔ square-free lemmas behind part (a), and the existence lemma behind part (b).
#check @Squarefree
#check @Int.squarefree_natAbs
#check @Int.squarefree_natCast
#check @Nat.squarefree_iff_prime_squarefree
#check @Nat.squarefree_iff_factorization_le_one
#check @Nat.squarefree_iff_nodup_primeFactorsList
#check @Nat.prod_primeFactors_of_squarefree
#check @Nat.primeFactors_prod
#check @Nat.sq_mul_squarefree_of_pos
