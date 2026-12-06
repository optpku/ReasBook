/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_17_1
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs

/-!
# Theorem 16.17.2: irreducible-quotient domains force unique factorization

Source (Shoup, Theorem 16.17.2, whose body calls it Theorem 16.34). The source passage reads:

> Theorem 16.34. Suppose `D` satisfies part (i) of Definition 16.33, namely that every non-zero
> element of `D` that is not a unit can be written as a product of irreducibles in `D`, and
> suppose that `D/pD` is an integral domain for every irreducible `p ∈ D`. Then `D` is a UFD.

The source works throughout in an integral domain `D`, supplied ambiently as
`[CommRing D] [IsDomain D]`. The source's `pD` is the principal ideal `Ideal.span {p}` and
`D ⧸ pD` is `D ⧸ Ideal.span ({p} : Set D)`. Source clause (i) is encoded by the ambient
`WfDvdMonoid D` class, which matches clause (i) modulo the unit case: `WfDvdMonoid.exists_factors`
gives a multiset of irreducibles whose product is associated to each non-zero element, while
units admit no irreducible factorization and are excluded from clause (i). The conclusion is
mathlib's canonical `UniqueFactorizationMonoid D`, so no new owner is introduced. The companion
`_iff` records that "`D/pD` is an integral domain" means that `pD` is a prime ideal.
-/

public section

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Theorem 16.17.2: let `D` be an integral domain in which every non-zero element has a
factorization into irreducibles (source clause (i), as `[WfDvdMonoid D]`), and suppose that for
every irreducible `p : D` the quotient ring `D ⧸ pD` (that is, `D ⧸ Ideal.span ({p} : Set D)`)
is an integral domain. Then `D` is a unique factorization domain. -/
theorem uniqueFactorization_of_irreducible_quotient [WfDvdMonoid D]
    (h : ∀ p : D, Irreducible p → IsDomain (D ⧸ Ideal.span ({p} : Set D))) :
    UniqueFactorizationMonoid D :=
  sorry

/-- The quotient–prime bridge behind Theorem 16.17.2: for any `p : D`, the quotient ring
`D ⧸ pD` is an integral domain exactly when the principal ideal `pD = Ideal.span {p}` is prime.
This is the canonical `Ideal.Quotient.isDomain_iff_prime` specialization used, together with
`Irreducible p`, to turn the source hypothesis into the product-divisibility fact that gives
uniqueness of factorizations. -/
theorem irreducible_quotient_isDomain_iff_span_isPrime {p : D} :
    IsDomain (D ⧸ Ideal.span ({p} : Set D)) ↔ (Ideal.span ({p} : Set D)).IsPrime :=
  sorry

end

/- The source's explicit factor-existence premise, before converting to WfDvdMonoid. -/
#check @Ch16.uniqueFactorization_of_irreducible_factors_and_domain_quotients
