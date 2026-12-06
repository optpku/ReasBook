/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Exercise 1.3.1: a product of pairwise relatively prime divisors divides `n`

Let `n` be an integer. Generalizing Exercise 1.2.4, if `{aᵢ}ᵢ₌₁ᵏ` is a pairwise relatively prime
family of integers, each `aᵢ` dividing `n`, then the product `∏ i, a i` also divides `n`. In §1.2
"relatively prime" means `Int.gcd (a i) (a j) = 1`.

The reusable mathematical owner of this fact already exists in mathlib as
`Finset.prod_dvd_of_coprime` (and its `Fintype` form `Fintype.prod_dvd_of_coprime`), stated over any
`CommSemiring` with the abstract pairwise predicate `IsCoprime`. This item therefore needs no new
owner: it records the source-faithful `ℤ` statements against the canonical `IsCoprime`, together
with the gcd-hypothesis restatement matching the source's literal wording. The `k = 2` case is the
dependency Exercise 1.2.4, whose canonical owner is `IsCoprime.mul_dvd`.
-/

public section

namespace Int

/-- Exercise 1.3.1 (1). If `{aᵢ}ᵢ₌₁ᵏ` is a pairwise relatively prime family of integers and each
`aᵢ` divides `n`, then the product `∏ i, a i` divides `n`. The family is the function
`a : Fin k → ℤ`, the source's pairwise "relatively prime" is captured by the canonical predicate
`IsCoprime` (`∀ i j, i ≠ j → IsCoprime (a i) (a j)`), and the conclusion is `(∏ i, a i) ∣ n`. This
is the source assertion with the ambient domain fixed to `ℤ`. -/
theorem prod_dvd_of_pairwise_isCoprime {k : ℕ} (a : Fin k → ℤ) (n : ℤ)
    (h : ∀ i j, i ≠ j → IsCoprime (a i) (a j)) (hdiv : ∀ i, a i ∣ n) :
    (∏ i, a i) ∣ n := sorry

/-- Exercise 1.3.1 (2), in the gcd form of the source. If `{aᵢ}ᵢ₌₁ᵏ` is a family of integers with
`Int.gcd (a i) (a j) = 1` for `i ≠ j` and each `aᵢ` divides `n`, then `∏ i, a i` divides `n`. This
is the source-faithful restatement of `Int.prod_dvd_of_pairwise_isCoprime` with the source's
literal "pairwise relatively prime" hypothesis `Int.gcd (a i) (a j) = 1`, bridged through
`Int.isCoprime_iff_gcd_eq_one`. -/
theorem prod_dvd_of_pairwise_gcd_eq_one {k : ℕ} (a : Fin k → ℤ) (n : ℤ)
    (h : ∀ i j, i ≠ j → Int.gcd (a i) (a j) = 1) (hdiv : ∀ i, a i ∣ n) :
    (∏ i, a i) ∣ n := sorry

end Int

end

-- Canonical owners reused by this exercise (documentation, not new declarations).
#check @Finset.prod_dvd_of_coprime
#check @Fintype.prod_dvd_of_coprime
#check @IsCoprime.mul_dvd
#check @Int.isCoprime_iff_gcd_eq_one
