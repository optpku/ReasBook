/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_3
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.UniqueFactorizationDomain.Basic

/-!
# Theorem 16.17.1: the UFD criterion through irreducible elements and principal ideals

Source (Shoup, Theorem 16.17.1). In a UFD `D`, if `c ∣ a * b` and `c` and `a` are relatively
prime then `c ∣ b`; in particular an irreducible `p` with `p ∣ a * b` divides `a` or `b`. This is
equivalent to: for irreducible `p` the quotient ring `D ⧸ pD` is an integral domain, and the ideal
`pD` is prime. The converse also holds.

Translation. `pD` is rendered as `Ideal.span ({p} : Set D)`, relatively prime as
`IsRelPrime`, integral domain as `IsDomain`, and prime ideal as `Ideal.IsPrime`. The item is split
into five atomic clauses; clause (5) is the converse and does not assume `D` is a UFD, it derives
it from prime factorizations (Definition 16.17.1 (i)) plus integrality of every `D ⧸ pD`.
-/

public section

namespace Ch16

variable {D : Type u} [CommRing D] [IsDomain D]

/-- **Theorem 16.17.1 (1)**: in a UFD `D`, if `c ∣ a * b` and `c` and `a` are relatively prime
(every common divisor of `c` and `a` is a unit), then `c ∣ b`. -/
theorem relPrime_dvd_of_dvd_mul [UniqueFactorizationMonoid D] {a b c : D} (hca : IsRelPrime c a)
    (hc : c ∣ a * b) : c ∣ b :=
  hca.dvd_of_dvd_mul_left hc

/-- **Theorem 16.17.1 (2)**: in a UFD `D`, an irreducible element `p` dividing a product `a * b`
divides one of the factors. -/
theorem irreducible_dvd_or_dvd [UniqueFactorizationMonoid D] {p a b : D} (hp : Irreducible p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp).dvd_mul.mp hab

/-- **Theorem 16.17.1 (3)**: in a UFD `D`, for an irreducible `p` the principal ideal `pD`
(that is, `Ideal.span ({p} : Set D)`) is a prime ideal. -/
theorem irreducible_span_isPrime [UniqueFactorizationMonoid D] {p : D} (hp : Irreducible p) :
    (Ideal.span ({p} : Set D)).IsPrime :=
  (Ideal.span_singleton_prime hp.ne_zero).mpr (UniqueFactorizationMonoid.irreducible_iff_prime.mp hp)

/-- **Theorem 16.17.1 (4)**: in a UFD `D`, for an irreducible `p` the quotient ring
`D ⧸ pD` (that is, `D ⧸ Ideal.span ({p} : Set D)`) is an integral domain. -/
theorem irreducible_quotient_isDomain [UniqueFactorizationMonoid D] {p : D}
    (hp : Irreducible p) : IsDomain (D ⧸ Ideal.span ({p} : Set D)) :=
  (Ideal.Quotient.isDomain_iff_prime _).mpr (irreducible_span_isPrime hp)

/-- **Theorem 16.17.1 (5)**: the converse. If every nonzero `a : D` is associated to a product of
primes (part (i) of Definition 16.17.1) and `D ⧸ pD` is an integral domain for every irreducible
`p : D`, then `D` is a unique factorization domain. -/
theorem uniqueFactorization_of_irreducible_quotient_isDomain
    (h_factors : ∀ a : D, a ≠ 0 → ∃ f : Multiset D, (∀ b ∈ f, Prime b) ∧ Associated f.prod a)
    (h_quot : ∀ p : D, Irreducible p → IsDomain (D ⧸ Ideal.span ({p} : Set D))) :
    UniqueFactorizationMonoid D :=
  UniqueFactorizationMonoid.of_exists_prime_factors h_factors

/-- The bridge behind the source's "this is equivalent to saying": for an irreducible `p`, the
quotient ring `D ⧸ pD` is an integral domain exactly when the ideal `pD` is a prime ideal. -/
theorem irreducible_quotient_isDomain_iff_span_isPrime [UniqueFactorizationMonoid D] {p : D}
    (hp : Irreducible p) :
    IsDomain (D ⧸ Ideal.span ({p} : Set D)) ↔ (Ideal.span ({p} : Set D)).IsPrime :=
  Ideal.Quotient.isDomain_iff_prime _


/-- The converse in Theorem 16.34 (PDF p. 471) only assumes existence of
irreducible factorizations. Primality of these factors follows from the
domain property of the quotient by each irreducible. -/
theorem uniqueFactorization_of_irreducible_factors_and_domain_quotients
    (hFactors : ∀ a : D, a ≠ 0 → ¬ IsUnit a →
      ∃ factors : Multiset D, (∀ p ∈ factors, Irreducible p) ∧ factors.prod = a)
    (hQuotients : ∀ p : D, Irreducible p → IsDomain (D ⧸ Ideal.span ({p} : Set D))) :
    UniqueFactorizationMonoid D := by
  apply UniqueFactorizationMonoid.of_exists_prime_factors
  intro a ha
  by_cases hu : IsUnit a
  · refine ⟨0, by simp, ?_⟩
    simpa only [Multiset.prod_zero] using (associated_one_iff_isUnit.mpr hu).symm
  obtain ⟨factors, hfactors, hprod⟩ := hFactors a ha hu
  refine ⟨factors, ?_, hprod ▸ Associated.refl a⟩
  intro p hp
  have hi := hfactors p hp
  exact (Ideal.span_singleton_prime hi.ne_zero).mp
    ((Ideal.Quotient.isDomain_iff_prime _).mp (hQuotients p hi))

end Ch16
