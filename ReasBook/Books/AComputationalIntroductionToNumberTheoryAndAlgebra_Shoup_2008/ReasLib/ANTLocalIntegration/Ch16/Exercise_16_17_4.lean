/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_17_2

/-!
# Exercise 16.17.4: cancellation by relatively prime divisors and the converse

Source (Shoup, Exercise 16.17.4). The passage reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 471.




followed by the converse of Theorem 16.17.2 (Theorem 16.34): if `D` satisfies part (i) of
Definition 16.17.1 (every nonzero element of the integral domain `D` is associated to a product of
irreducibles) and `D/pD` is an integral domain for every irreducible `p`, then `D` is a UFD.

Translation bridges. "Relatively prime" is `IsRelPrime`. The source's `pD` is the principal ideal
`Ideal.span ({p} : Set R)`, and `D/pD` is the quotient ring `R ⧸ Ideal.span ({p} : Set R)`.
"UFD" is `UniqueFactorizationMonoid`; since that class does not imply integrality, the
integral-domain assumption `[IsDomain R]` is carried explicitly. Source part (i) of
Definition 16.17.1 is encoded by the ambient class `WfDvdMonoid`. The independent clauses of the
exercise are stated as separate atomic theorems rather than one conjunction.
-/

public section

universe u

namespace Ch16

variable {R : Type u} [CommRing R] [IsDomain R]

/-- Exercise 16.17.4 (1): in a unique factorization domain, if `c ∣ a * b` and `c` is relatively
prime to `a`, then `c ∣ b`. -/
theorem exercise_16_17_4 [UniqueFactorizationMonoid R] (a b c : R) (hca : IsRelPrime c a)
    (hc : c ∣ a * b) : c ∣ b :=
  sorry

/-- Exercise 16.17.4 (2): in a unique factorization domain, if `p` is irreducible and `p ∣ a * b`,
then `p ∣ a` or `p ∣ b`. -/
theorem exercise_16_17_4_irreducible_dvd_or_dvd [UniqueFactorizationMonoid R] {p a b : R}
    (hp : Irreducible p) (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  sorry

/-- Exercise 16.17.4 (3): in a unique factorization domain, for irreducible `p` the principal ideal
`pR = Ideal.span ({p} : Set R)` is a prime ideal. -/
theorem exercise_16_17_4_irreducible_span_isPrime [UniqueFactorizationMonoid R] {p : R}
    (hp : Irreducible p) : (Ideal.span ({p} : Set R)).IsPrime :=
  sorry

/-- Exercise 16.17.4 (4): in a unique factorization domain, for irreducible `p` the quotient ring
`R ⧸ pR` is an integral domain. -/
theorem exercise_16_17_4_irreducible_quotient_isDomain [UniqueFactorizationMonoid R] {p : R}
    (hp : Irreducible p) : IsDomain (R ⧸ Ideal.span ({p} : Set R)) :=
  sorry

/-- Exercise 16.17.4 (5): for irreducible `p`, saying that `R ⧸ pR` is an integral domain is
equivalent to saying that the ideal `pR = Ideal.span ({p} : Set R)` is prime. -/
theorem exercise_16_17_4_quotient_domain_iff_prime [UniqueFactorizationMonoid R] {p : R}
    (hp : Irreducible p) :
    IsDomain (R ⧸ Ideal.span ({p} : Set R)) ↔ (Ideal.span ({p} : Set R)).IsPrime :=
  sorry

variable {D : Type u} [CommRing D] [IsDomain D]

/-- Exercise 16.17.4 (converse): let `D` be an integral domain satisfying part (i) of
Definition 16.17.1, as the ambient class `WfDvdMonoid D`. If `D ⧸ pD` is an integral domain for
every irreducible `p : D`, then `D` is a unique factorization domain. -/
theorem exercise_16_17_4_converse [WfDvdMonoid D]
    (h_quot : ∀ p : D, Irreducible p → IsDomain (D ⧸ Ideal.span ({p} : Set D))) :
    UniqueFactorizationMonoid D :=
  sorry

end Ch16
