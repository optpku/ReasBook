/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_17_2
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Theorem 16.17.8: greatest common divisors in a principal ideal domain

Source (Shoup, Theorem 16.17.8). Let `D` be a principal ideal domain. For all `a, b ∈ D`, there
exists a greatest common divisor `d` of `a` and `b`, and moreover `aD + bD = dD`.

Translation. A principal ideal domain is `[CommRing R] [IsDomain R] [IsPrincipalIdealRing R]`;
"`d` is a greatest common divisor of `a` and `b`" is the predicate `IsGCD a b d` of Definition
16.17.2; and the principal ideals `aD + bD` and `dD` are `Ideal.span ({a, b} : Set R)` and
`Ideal.span ({d} : Set R)`. In a principal ideal domain these spans are equivalent to the ideal sum
`Ideal.span {a} ⊔ Ideal.span {b}`. The canonical operation `IsBezout.gcd` supplies a witness, while
the source theorem itself keeps only the existential and does not normalize its choice.
-/

public section

namespace Ch16

/-- Theorem 16.17.8: in a principal ideal domain, for all `a` and `b` there is a greatest common
divisor `d` of `a` and `b` such that `aD + bD = dD`, formalized as
`Ideal.span {a, b} = Ideal.span {d}`. -/
theorem exists_isGCD_and_span_pair_eq_span (R : Type u) [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (a b : R) :
    ∃ d : R, IsGCD a b d ∧
      Ideal.span ({a, b} : Set R) = Ideal.span ({d} : Set R) :=
  sorry

/-- The canonical gcd produces the source's ideal identity: in a principal ideal domain
`aD + bD = (IsBezout.gcd a b)D`. -/
theorem span_pair_eq_span_gcd (R : Type u) [CommRing R] [IsPrincipalIdealRing R]
    (a b : R) :
    Ideal.span ({a, b} : Set R) = Ideal.span ({IsBezout.gcd a b} : Set R) :=
  sorry

/-- Bridge from the source's `aD + bD` presentation to the two-element span and the binary
supremum of the principal ideals `aD` and `bD`. -/
theorem span_pair_eq_sup_span (R : Type u) [CommRing R] (a b : R) :
    Ideal.span ({a, b} : Set R) = Ideal.span ({a} : Set R) ⊔ Ideal.span ({b} : Set R) :=
  sorry

end Ch16

end
