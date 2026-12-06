/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch1.Exercise_1_3_7_Factorization

/-!
# Rational prime factorization (Reconstruction and uniqueness)

The two structural facts about the exponent owner `Rat.factorization` that encode Exercise 1.3.7:

* `Rat.prod_factorization` reconstructs a non-zero rational `q` from its sign `q.num.sign` and the
  finite product `∏ p ∈ (factorization q).support, p ^ (factorization q p)` over the primes of its
  support, `0` at every other prime;
* `Rat.factorization_unique` identifies two canonical expressions
  `q = q.num.sign * ∏ p ∈ s, p ^ (e p)` (with `s` a finite set of primes, `e p ≠ 0` on `s`, and
  `s` containing exactly the primes occurring in `q`) by forcing `e p` to agree with
  `(factorization q) p` at every `p ∈ s`, i.e. the expression is unique up to a reordering of the
  primes.

The source-facing labeled entries live in `Ch1/Exercise_1_3_7.lean`.
-/

public section

namespace Rat

/-- Reconstruction: every non-zero rational `q` is the sign `q.num.sign` times the finite product,
over the primes `p` of `(factorization q).support`, of `p` raised to the exponent
`(factorization q) p`. This is the `± p₁^{e₁} ⋯ pᵣ^{eᵣ}` presentation of the source, with the
sign kept explicit and with the distinct primes `p₁, …, pᵣ` being the members of the support. -/
theorem prod_factorization (q : ℚ) (hq : q ≠ 0) :
    q = (q.num.sign : ℚ) *
      ∏ p ∈ (factorization q).support, (p : ℚ) ^ (factorization q p) := sorry

/-- Uniqueness up to reordering of the prime factorization of a non-zero rational. If `s` is a
finite set of primes, `e : ℕ → ℤ` has non-zero exponents `e p ≠ 0` at every `p ∈ s`, `s` contains
exactly the primes occurring in `q` (that is, `(factorization q) p = 0` for `p ∉ s`), and
`q = q.num.sign * ∏ p ∈ s, p ^ e p`, then `e p` equals `(factorization q) p` at every `p ∈ s`, and
every prime with `(factorization q) p ≠ 0` lies in `s`. Thus two expressions for `q` with the same
sign and the same set of occurring primes agree on the exponents regardless of the order in which
the primes are listed. -/
theorem factorization_unique {q : ℚ} (hq : q ≠ 0) {s : Finset ℕ} {e : ℕ → ℤ}
    (hsp : ∀ p ∈ s, p.Prime) (hne : ∀ p ∈ s, e p ≠ 0)
    (hoff : ∀ p, p ∉ s → factorization q p = 0)
    (hprod : q = (q.num.sign : ℚ) * ∏ p ∈ s, (p : ℚ) ^ e p) :
    (∀ p ∈ s, e p = factorization q p) ∧
      (∀ p, factorization q p ≠ 0 → p ∈ s) := sorry

end Rat

end
