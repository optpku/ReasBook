/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Lemma_16_5_1

/-!
# Lemma 16.5.2

"A computational introduction to number theory and algebra", §16.2 (*The field of fractions of an
integral domain*):

> Let `(a₁, b₁), (a₁', b₁'), (a₂, b₂), (a₂', b₂') ∈ S`, where `(a₁, b₁) ∼ (a₁', b₁')` and
> `(a₂, b₂) ∼ (a₂', b₂')`. Then `(a₁ b₂ + a₂ b₁, b₁ b₂) ∼ (a₁' b₂' + a₂' b₁', b₁' b₂')` and
> `(a₁ a₂, b₁ b₂) ∼ (a₁' a₂', b₁' b₂')`.

Here `S = D × nonZeroDivisors D` and `∼` is `Ch16.fractionRel K` from Lemma 16.5.1, the equality of
the formal fractions `IsLocalization.mk' K` in the fraction field `K`. The source representatives of
the sum and the product are the concrete data `fractionAddRep` and `fractionMulRep`; the two
displayed congruences are the atoms `fractionRel_add_mk` (1) and `fractionRel_mul_mk` (2). Together
they show that addition and multiplication of formal fractions are independent of the chosen
representatives.
-/

@[expose] public section

namespace Ch16

universe u v

variable {D : Type u} [CommRing D]

/-- The source representative of the sum of the formal fractions `x` and `y`: the pair
`(x.1 * y.2 + y.1 * x.2, x.2 * y.2)`, whose denominator `x.2 * y.2` is a non-zero-divisor because
`x.2` and `y.2` are. -/
def fractionAddRep (x y : D × nonZeroDivisors D) : D × nonZeroDivisors D :=
  (x.1 * (y.2 : D) + y.1 * (x.2 : D), ⟨x.2 * y.2, mul_mem_nonZeroDivisors.2 ⟨x.2.2, y.2.2⟩⟩)

/-- The source representative of the product of the formal fractions `x` and `y`: the pair
`(x.1 * y.1, x.2 * y.2)`, whose denominator `x.2 * y.2` is a non-zero-divisor because `x.2` and
`y.2` are. -/
def fractionMulRep (x y : D × nonZeroDivisors D) : D × nonZeroDivisors D :=
  (x.1 * y.1, ⟨x.2 * y.2, mul_mem_nonZeroDivisors.2 ⟨x.2.2, y.2.2⟩⟩)

/-- The sum representative `fractionAddRep x y` encodes the sum of the formal fractions `x` and `y`
in the fraction field `K`. -/
theorem fractionAddRep_mk' (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    IsLocalization.mk' K (fractionAddRep x y).1 (fractionAddRep x y).2 =
      IsLocalization.mk' K x.1 x.2 + IsLocalization.mk' K y.1 y.2 := by
        apply IsLocalization.mk'_add

/-- The product representative `fractionMulRep x y` encodes the product of the formal fractions `x`
and `y` in the fraction field `K`. -/
theorem fractionMulRep_mk' (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    (x y : D × nonZeroDivisors D) :
    IsLocalization.mk' K (fractionMulRep x y).1 (fractionMulRep x y).2 =
      IsLocalization.mk' K x.1 x.2 * IsLocalization.mk' K y.1 y.2 := by
        exact IsLocalization.mk'_mul K x.1 y.1 x.2 y.2

/-- Lemma 16.5.2 (1): if `(a₁, b₁) ∼ (a₁', b₁')` and `(a₂, b₂) ∼ (a₂', b₂')`, then the sum
representatives are related,
`(a₁ b₂ + a₂ b₁, b₁ b₂) ∼ (a₁' b₂' + a₂' b₁', b₁' b₂')`. -/
theorem fractionRel_add_mk (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    {x x' y y' : D × nonZeroDivisors D}
    (hx : fractionRel K x x') (hy : fractionRel K y y') :
    fractionRel K (fractionAddRep x y) (fractionAddRep x' y') := by
      apply (fractionRel_def K _ _).2
      rw [fractionAddRep_mk', fractionAddRep_mk']
      rw [(fractionRel_def K _ _).1 hx, (fractionRel_def K _ _).1 hy]

/-- Lemma 16.5.2 (2): if `(a₁, b₁) ∼ (a₁', b₁')` and `(a₂, b₂) ∼ (a₂', b₂')`, then the product
representatives are related, `(a₁ a₂, b₁ b₂) ∼ (a₁' a₂', b₁' b₂')`. -/
theorem fractionRel_mul_mk (K : Type v) [CommRing K] [Algebra D K] [IsFractionRing D K]
    {x x' y y' : D × nonZeroDivisors D}
    (hx : fractionRel K x x') (hy : fractionRel K y y') :
    fractionRel K (fractionMulRep x y) (fractionMulRep x' y') := by
      apply (fractionRel_def K _ _).2
      rw [fractionMulRep_mk', fractionMulRep_mk']
      rw [(fractionRel_def K _ _).1 hx, (fractionRel_def K _ _).1 hy]

end Ch16

end
