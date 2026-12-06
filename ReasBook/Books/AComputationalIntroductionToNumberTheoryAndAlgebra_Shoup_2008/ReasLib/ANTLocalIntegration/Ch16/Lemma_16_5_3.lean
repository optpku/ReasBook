/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Lemma_16_5_2

/-!
# Lemma 16.5.3

"A computational introduction to number theory and algebra", §16.2 (*The field of fractions of an
integral domain*):

> With addition and multiplication as defined above, `K` is a ring, with additive identity
> `IsLocalization.mk' K 0 1` and multiplicative identity `IsLocalization.mk' K 1 1`.

The class of a formal fraction `a / b` is `IsLocalization.mk' K a b` for `b : nonZeroDivisors D`.
Mathlib already provides the ring structure on the fraction field `K` through the
`IsFractionRing`/`Field` instances, and the identity representatives are the localization
identities `IsLocalization.mk'_zero` and `IsLocalization.mk'_one`. The formal representatives of
the sum and product themselves live in Lemma 16.5.2 (`Ch16.fractionAddRep`, `Ch16.fractionMulRep`).
-/

@[expose] public section

namespace Ch16

universe u v

variable {D : Type u} [CommRing D] [IsDomain D]

/-- The source sum carried into `K`: the class of the formal fraction `(a₁ b₂ + a₂ b₁, b₁ b₂)` of
`fractionAddRep`, read in the fraction field `K` through `IsLocalization.mk'`. -/
noncomputable def fractionAdd (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) : K :=
  IsLocalization.mk' K (fractionAddRep x y).1 (fractionAddRep x y).2

/-- The source product carried into `K`: the class of the formal fraction `(a₁ a₂, b₁ b₂)` of
`fractionMulRep`, read in the fraction field `K` through `IsLocalization.mk'`. -/
noncomputable def fractionMul (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) : K :=
  IsLocalization.mk' K (fractionMulRep x y).1 (fractionMulRep x y).2

/-- The source sum `fractionAdd` is independent of the representative classes of its inputs: equal
formal fractions under `fractionRel` give the same value in `K`. -/
theorem fractionAdd_eq_of_fractionRel (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    {x x' y y' : D × nonZeroDivisors D} (hx : fractionRel K x x') (hy : fractionRel K y y') :
    fractionAdd K x y = fractionAdd K x' y' := sorry

/-- The source product `fractionMul` is independent of the representative classes of its inputs:
equal formal fractions under `fractionRel` give the same value in `K`. -/
theorem fractionMul_eq_of_fractionRel (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    {x x' y y' : D × nonZeroDivisors D} (hx : fractionRel K x x') (hy : fractionRel K y y') :
    fractionMul K x y = fractionMul K x' y' := sorry

/-- The source-induced sum `fractionAdd` is exactly the addition of the fraction field `K`. -/
theorem fractionAdd_eq_add (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    fractionAdd K x y = IsLocalization.mk' K x.1 x.2 + IsLocalization.mk' K y.1 y.2 := sorry

/-- The source-induced product `fractionMul` is exactly the multiplication of the fraction field
`K`. -/
theorem fractionMul_eq_mul (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    fractionMul K x y = IsLocalization.mk' K x.1 x.2 * IsLocalization.mk' K y.1 y.2 := sorry

/-- Lemma 16.5.3 (1): the additive identity of `K` is the class `IsLocalization.mk' K 0 1`, namely
`IsLocalization.mk' K (0 : D) (1 : nonZeroDivisors D) = 0` in the fraction field `K`. -/
theorem fractionRing_zero (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K] :
    IsLocalization.mk' K (0 : D) (1 : nonZeroDivisors D) = 0 := sorry

/-- Lemma 16.5.3 (2): the multiplicative identity of `K` is the class `IsLocalization.mk' K 1 1`,
namely `IsLocalization.mk' K (1 : D) (1 : nonZeroDivisors D) = 1` in the fraction field `K`. -/
theorem fractionRing_one (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K] :
    IsLocalization.mk' K (1 : D) (1 : nonZeroDivisors D) = 1 := sorry

/-- Worked standard case: in the fraction field `ℚ` of `ℤ`, the additive identity is
`IsLocalization.mk' ℚ (0 : ℤ) (1 : nonZeroDivisors ℤ) = 0`. -/
theorem fractionRing_zero_int_rat :
    IsLocalization.mk' ℚ (0 : ℤ) (1 : nonZeroDivisors ℤ) = 0 := sorry

/-- Worked standard case: in the fraction field `ℚ` of `ℤ`, the multiplicative identity is
`IsLocalization.mk' ℚ (1 : ℤ) (1 : nonZeroDivisors ℤ) = 1`. -/
theorem fractionRing_one_int_rat :
    IsLocalization.mk' ℚ (1 : ℤ) (1 : nonZeroDivisors ℤ) = 1 := sorry

end Ch16

end
