/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Example_16_17_1_NegThree
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.AdjoinRoot

/-!
# Example 16.17.1: `ℤ[√-3]` is not a unique factorization domain

The complex numbers `a + b * √-3` with `a b : ℤ` form the subring
`Example16_17_1.subring` of `ℂ`. This file states, in the literal subring model:

* that the subring is an integral domain;
* the norm formula `N(a + b√-3) = a ^ 2 + 3b ^ 2` and that its units are exactly `±1`;
* the two factorizations `4 = 2 * 2 = (1 + √-3) * (1 - √-3)`;
* that `2`, `1 + √-3`, and `1 - √-3` are irreducible and `2` is associate to
  neither conjugate;
* that the ring is not a unique factorization monoid.

The coefficient-side facts live in `Ch16.Example_16_17_1_NegThree`; here they are
transported along `toSubringRingEquiv : Zsqrtd (-3) ≃+* subring`. The two factorizations
are visibly distinct because the units are exactly `±1`, so no associativity can
match a factor of `2` with a factor of `1 ± √-3`.
-/

open Example16_17_1

public section

namespace Example16_17_1

/-- The element `1 + √-3` of the subring `ℤ[√-3]`, the image of the
explicit coefficient element `toCoeffsOf 1 1`. -/
@[expose] noncomputable def oneAddSqrtNegThree : subring :=
  toSubring (toCoeffsOf 1 1)

/-- The element `1 - √-3` of the subring `ℤ[√-3]`, the image of the
explicit coefficient element `toCoeffsOf 1 (-1)`. -/
@[expose] noncomputable def oneSubSqrtNegThree : subring :=
  toSubring (toCoeffsOf 1 (-1))

/-- At complex level, `oneAddSqrtNegThree` is `1 + √-3`. -/
theorem coe_oneAddSqrtNegThree :
    ((oneAddSqrtNegThree : subring) : ℂ) = 1 + sqrtNegThree :=
  sorry

/-- At complex level, `oneSubSqrtNegThree` is `1 - √-3`. -/
theorem coe_oneSubSqrtNegThree :
    ((oneSubSqrtNegThree : subring) : ℂ) = 1 - sqrtNegThree :=
  sorry

/-- The explicit coefficient representative `x + y * √-3` maps back to
`x + y * √-3` in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem toSubring_toCoeffsOf (x y : ℤ) :
    ((toSubring (toCoeffsOf x y) : subring) : ℂ) = (x : ℂ) + y * sqrtNegThree :=
  sorry

/-- The subring `ℤ[√-3] ⊆ ℂ` is an integral domain. -/
theorem subring_isDomain : IsDomain subring :=
  sorry

/-- Any preimage under `Zsqrtd (-3) ≃+* ℤ[√-3]` of `2` is associate to the explicit
coefficient element `2 + 0√-3`. This records that the literal subring element `2`
corresponds to explicit coefficient data, without introducing a choice witness. -/
theorem associated_toCoeffsOf_two_of_map_eq_two (z : Zsqrtd (-3))
    (hz : toSubringRingEquiv z = (2 : subring)) :
    Associated (toCoeffsOf 2 0) z :=
  sorry

/-- The units of `ℤ[√-3]` are exactly `±1`. -/
theorem subring_isUnit_iff (z : subring) : IsUnit z ↔ z = 1 ∨ z = -1 :=
  sorry

/-- `2` is irreducible in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_irreducible_two : Irreducible (2 : subring) :=
  sorry

/-- `1 + √-3` is irreducible in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_irreducible_oneAddSqrtNegThree : Irreducible oneAddSqrtNegThree :=
  sorry

/-- `1 - √-3` is irreducible in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_irreducible_oneSubSqrtNegThree : Irreducible oneSubSqrtNegThree :=
  sorry

/-- `2` is not associate to `1 + √-3` in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_not_associated_two_oneAdd :
    ¬ Associated (2 : subring) oneAddSqrtNegThree :=
  sorry

/-- `2` is not associate to `1 - √-3` in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_not_associated_two_oneSub :
    ¬ Associated (2 : subring) oneSubSqrtNegThree :=
  sorry

/-- The displayed factorization `4 = 2 * 2` in the subring `ℤ[√-3] ⊆ ℂ`. -/
theorem subring_four_eq_two_mul_two :
    (4 : subring) = (2 : subring) * (2 : subring) :=
  sorry

/-- The displayed factorization `4 = (1 + √-3) * (1 - √-3)` in the subring
`ℤ[√-3] ⊆ ℂ`, where `1 + √-3` and `1 - √-3` are the images of the
corresponding coefficient elements. -/
theorem subring_four_eq_one_add_mul_one_sub :
    (4 : subring) = oneAddSqrtNegThree * oneSubSqrtNegThree :=
  sorry

/-- **Example 16.17.1** (printed source Example 16.22). The subring `ℤ[√-3] ⊆ ℂ` of
complex numbers `a + b√-3` (`a b : ℤ`) is an integral domain, but it is not a
unique factorization monoid. The accompanying companion theorems state the
integral-domain property, the norm `N(a + b√-3) = a ^ 2 + 3b ^ 2`, the unit
classification `±1`, the two factorizations `4 = 2 * 2 = (1+√-3)(1-√-3)`, the
irreducibility of `2` and `1 ± √-3`, and the non-associativity of `2` with each conjugate. -/
theorem subring_not_uniqueFactorizationMonoid : ¬ UniqueFactorizationMonoid subring :=
  sorry

/-- The coefficient ring `Zsqrtd (-3)` is not a unique factorization monoid. -/
theorem not_uniqueFactorizationMonoid : ¬ UniqueFactorizationMonoid (Zsqrtd (-3)) :=
  sorry


/-- The equivalent quotient presentation in Example 16.22 (PDF p. 469). -/
theorem quotient_Xsq_add_three_equiv :
    ∃ e : AdjoinRoot (Polynomial.X ^ 2 + 3 : Polynomial ℤ) ≃+* subring,
      ((e (AdjoinRoot.root (Polynomial.X ^ 2 + 3 : Polynomial ℤ)) : subring) : ℂ) =
        sqrtNegThree := sorry

end Example16_17_1
