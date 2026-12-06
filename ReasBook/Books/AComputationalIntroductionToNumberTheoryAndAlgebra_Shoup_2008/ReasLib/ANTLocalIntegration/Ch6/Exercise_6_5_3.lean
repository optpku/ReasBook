/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch6.Exercise_6_5_3_AddOrderExp
public import Mathlib.Algebra.Group.Submonoid.Membership

/-!
# Exercise 6.5.3: the order of `a` from the annihilator of `m`

Shoup, Exercise 6.40 (carried under this item's label `Exercise 6.5.3`, §6.5 Cyclic groups).

Let `G` be an abelian group, `a ∈ G`, and `m` a positive integer with `m • a = 0`. Write
`m = p₁^{e₁}···pᵣ^{eᵣ}` in prime factors, and for each `i` let `fᵢ` be the largest non-negative
integer with `fᵢ ≤ eᵢ` and `(m / pᵢ^{fᵢ}) • a = 0`. The exercise asks for the element order
`ord(a) = p₁^{e₁−f₁}···pᵣ^{eᵣ−fᵣ}`.

Translation. The source's `ord(a)` is the canonical `addOrderOf a`, the integer `m` is taken as
`m : ℕ` with its prime factorization owned by `Nat.factorization` and `Nat.primeFactors`, and the
per-prime exponent `fᵢ` is the concrete datum `Ch6.addNsmulOrderExp m a p` (the supremum of the
admissible exponents), so that `eᵢ − fᵢ = m.factorization p - Ch6.addNsmulOrderExp m a p`. The main
labeled entry is the resulting product formula, with the divisor bridge `addOrderOf a ∣ m` and the
canonical order factorization collected as companions.

The source writes `m ∈ ℤ`; the faithful additive reading here is `m : ℕ`, `0 < m`, `m • a = 0`,
since `addOrderOf` is a natural number and the ℤ-annihilator reduces to its absolute value.
-/

public section

universe u

namespace Ch6

/-- Exercise 6.5.3: if `m > 0` and `m • a = 0` in an abelian monoid `G`, then the additive order
of `a` factors as `ord(a) = p₁^{e₁−f₁}···pᵣ^{eᵣ−fᵣ}`. In canonical form, with
`fᵢ = addNsmulOrderExp m a pᵢ` the largest admissible exponent and `eᵢ = m.factorization pᵢ`,

  `addOrderOf a = ∏ p ∈ m.primeFactors, p ^ (m.factorization p - addNsmulOrderExp m a p)`.

Each exponent `eᵢ − fᵢ` is the `pᵢ`-adic exponent of `ord(a)`. -/
theorem addOrderOf_nsmul_eq_prod_primeFactors_pow_expSubMaxF {G : Type u} [AddCommMonoid G] (m : ℕ)
    (a : G) (hm : 0 < m) (ha : m • a = 0) :
    addOrderOf a = ∏ p ∈ m.primeFactors, p ^ (m.factorization p - addNsmulOrderExp m a p) :=
  sorry

/-- The source's underlying divisibility fact: if `m • a = 0` then `ord(a) ∣ m`, i.e. the order of
`a` divides the annihilator. This is the hypothesis-consumption bridge that lets the formula of
Exercise 6.5.3 be read as a factorization of `ord(a)` extracted from that of any annihilator `m`
of `a`. -/
theorem addOrderOf_dvd_nsmul_of_smul_eq_zero {G : Type u} [AddMonoid G] (m : ℕ) (a : G)
    (ha : m • a = 0) :
    addOrderOf a ∣ m :=
  sorry

end Ch6

end

-- Canonical mathlib and item owners reused by Exercise 6.5.3: the additive order owner, its
-- order-`n` characterization, the prime-factorization owners, and the item's own leaves.
#check @addOrderOf
#check @addOrderOf_eq_iff
#check @addOrderOf_dvd_iff_nsmul_eq_zero
#check @IsOfFinAddOrder
#check @Nat.factorization
#check @Nat.Prime.pow_dvd_iff_le_factorization
#check @Nat.Prime.dvd_iff_one_le_factorization
#check @Nat.prod_primeFactors_pow_factorization
#check Ch6.addNsmulOrderExp
#check Ch6.addNsmulOrderExp_spec
#check Ch6.addOrderOf_nsmul_eq_prod_primeFactors_pow_expSubMaxF
#check Ch6.addOrderOf_dvd_nsmul_of_smul_eq_zero
#check Ch6.addOrderOf_eq_prod_primeFactors_pow_factorization
