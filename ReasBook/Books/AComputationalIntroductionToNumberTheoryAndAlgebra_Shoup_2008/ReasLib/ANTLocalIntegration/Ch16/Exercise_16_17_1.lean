/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Theorem_16_17_1
public import Mathlib.Algebra.Divisibility.Units
public import Mathlib.RingTheory.Ideal.Quotient.Basic

/-!
# Exercise 16.17.1: cancellation by a relatively prime divisor in a UFD

Source (Shoup, Exercise 16.17.1). The passage reads:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 471.




Here `D` is an integral domain carrying the ambient UFD structure `UniqueFactorizationMonoid D`,
`c` and `a` relatively prime is mathlib's `IsRelPrime c a` (see Definition 16.17.2), and the
principal ideal `pD` is `Ideal.span ({p} : Set D)`. The three independent assertions are stated as
atomic theorems below:

1. relative-prime cancellation `c ∣ ab` ⟹ `c ∣ b`;
2. an irreducible `p` dividing `a * b` divides one factor;
3. for irreducible `p`, `D ⧸ pD` is an integral domain if and only if `pD` is a prime ideal,
   which packages the source's "and the ideal `pD` is a prime ideal".
-/

public section

variable {D : Type u} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]

/-- **Exercise 16.17.1 (1)**: in a UFD `D`, if `c ∣ a * b` and `c` and `a` are relatively prime
(every common divisor of `c` and `a` is a unit), then `c ∣ b`. -/
theorem exercise_16_17_1_relPrime_dvd_of_dvd_mul (a b c : D) (hca : IsRelPrime c a)
    (hc : c ∣ a * b) : c ∣ b :=
  sorry

/-- **Exercise 16.17.1 (2)**: in a UFD `D`, an irreducible element `p` dividing a product `a * b`
divides one of the factors. -/
theorem exercise_16_17_1_irreducible_dvd_or_dvd {p a b : D} (hp : Irreducible p)
    (hab : p ∣ a * b) : p ∣ a ∨ p ∣ b :=
  sorry

/-- **Exercise 16.17.1 (3)**: in a UFD `D`, for an irreducible `p` the quotient ring `D ⧸ pD` is
an integral domain if and only if the principal ideal `pD` is a prime ideal. -/
theorem exercise_16_17_1_quotient_isDomain_iff_span_isPrime {p : D} (hp : Irreducible p) :
    IsDomain (D ⧸ Ideal.span ({p} : Set D)) ↔ (Ideal.span ({p} : Set D)).IsPrime :=
  sorry
