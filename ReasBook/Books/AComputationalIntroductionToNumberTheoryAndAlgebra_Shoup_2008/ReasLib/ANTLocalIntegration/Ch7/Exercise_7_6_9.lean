/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Exercise_7_5_5
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Basic

public section

/-!
# Exercise 7.6.9: `(I + S) / I ≅ S / (I ∩ S)`

Source (Exercise 7.54, §7.4): let `I` be an ideal of the commutative ring `R` and `S` a subring
of `R`. Then `I ∩ S` is an ideal of `S`, `I` is an ideal of the subring `I + S`, and there is a
ring isomorphism `(I + S) / I ≃ S / (I ∩ S)`.

The source objects `I + S` and `I` inside that subring are the elementwise sum subring
`Ideal.addSubring I S` and the two-sided ideal `Ideal.addSubringIdeal I S` from Exercise 7.5.5
(EXERCISE 7.29). The isomorphism is realized as the first isomorphism theorem for the composite
`S ⟶ (I + S) ⧸ I` of the inclusion of `S` and the quotient map of the subring `I + S` by its
ideal `I`. This composite is surjective, because every element of `I + S` is congruent modulo
`I` to an element of `S`, and its kernel consists exactly of the elements of `S` lying in `I`,
i.e. of `I ∩ S`.
-/

universe u

namespace Ch7

open Ideal

variable {R : Type u} [CommRing R]

/-- The ideal of the subring `S ≤ R` cut out by the ideal `I ≤ R`, i.e. `I ∩ S` viewed as an
ideal of `S`. -/
def intersectionIdeal (I : Ideal R) (S : Subring R) : Ideal S :=
  I.comap (S.subtype : S →+* R)

/-- The ideal `I` of `R` viewed as an ideal of the subring `I + S`, reusing the two-sided ideal
`I.addSubringIdeal S` from Exercise 7.5.5. -/
def idealInSumSubring (I : Ideal R) (S : Subring R) : Ideal (I.addSubring S) :=
  (I.addSubringIdeal S).asIdeal

/-- The inclusion of `S` into the subring `I + S`, using `S ≤ I + S` from Exercise 7.5.5. -/
def inclusionSumSubring (I : Ideal R) (S : Subring R) : S →+* I.addSubring S :=
  Subring.inclusion (I.subring_le_addSubring S)

/-- The inclusion `S ⟶ I + S` is the identity on the underlying elements of `R`. -/
theorem inclusionSumSubring_coe (I : Ideal R) (S : Subring R) (s : S) :
    ((inclusionSumSubring I S s : I.addSubring S) : R) = s :=
  sorry

/-- The composite `S ⟶ (I + S) ⧸ I` of the inclusion of `S` and the quotient map by the ideal
`I` of the subring `I + S`. -/
def restrictionToQuotient (I : Ideal R) (S : Subring R) :
    S →+* (I.addSubring S) ⧸ idealInSumSubring I S :=
  (Ideal.Quotient.mk (idealInSumSubring I S)).comp (inclusionSumSubring I S)

/-- The kernel of the restricted quotient map `S ⟶ (I + S) ⧸ I` is `I ∩ S`. -/
theorem ideal_ker_restrictionToQuotient (I : Ideal R) (S : Subring R) :
    RingHom.ker (restrictionToQuotient I S) = intersectionIdeal I S :=
  sorry

/-- The restricted quotient map `S ⟶ (I + S) ⧸ I` is surjective: every element of `I + S` is
congruent modulo `I` to an element of `S`. -/
theorem restrictionToQuotient_surjective (I : Ideal R) (S : Subring R) :
    Function.Surjective (restrictionToQuotient I S) :=
  sorry

/-- Every element of `I ∩ S` lies in the kernel of the restricted quotient map. -/
theorem restrictionToQuotient_eq_zero_of_mem_intersectionIdeal (I : Ideal R) (S : Subring R)
    {s : S} (hs : s ∈ intersectionIdeal I S) : restrictionToQuotient I S s = 0 :=
  sorry

/-- The value of the restricted quotient map on an element of `S`, as a quotient class. -/
theorem restrictionToQuotient_apply_mk (I : Ideal R) (S : Subring R) (s : S) :
    restrictionToQuotient I S s = Ideal.Quotient.mk (idealInSumSubring I S) (inclusionSumSubring I S s) :=
  sorry

/-- `Exercise 7.6.9` (source EXERCISE 7.54): for an ideal `I` of `R` and a subring `S ≤ R`, there
is a ring isomorphism
`(I + S) ⧸ I ≃+* S ⧸ (I ∩ S)`. -/
noncomputable def Exercise_7_6_9 (I : Ideal R) (S : Subring R) :
    (I.addSubring S) ⧸ idealInSumSubring I S ≃+* S ⧸ intersectionIdeal I S :=
  ((restrictionToQuotient I S).quotientKerEquivOfSurjective
    (restrictionToQuotient_surjective I S)).symm.trans
    (Ideal.quotEquivOfEq (ideal_ker_restrictionToQuotient I S))

/-- The forward equivalence `(I + S) ⧸ I ≃+* S ⧸ (I ∩ S)` sends the class of `x` to the class of
a representative `s ∈ S` with `x - s ∈ I`. -/
theorem Exercise_7_6_9_apply (I : Ideal R) (S : Subring R) (x : I.addSubring S) :
    ∃ s : S, (x : R) - s ∈ I ∧
      Exercise_7_6_9 I S (Ideal.Quotient.mk (idealInSumSubring I S) x) =
        Ideal.Quotient.mk (intersectionIdeal I S) s :=
  sorry

/-- The inverse equivalence `S ⧸ (I ∩ S) ≃+* (I + S) ⧸ I` sends the class of `s ∈ S` to the
class of `s` in `I + S`. -/
theorem Exercise_7_6_9_symm_apply (I : Ideal R) (S : Subring R) (s : S) :
    (Exercise_7_6_9 I S).symm (Ideal.Quotient.mk (intersectionIdeal I S) s) =
      Ideal.Quotient.mk (idealInSumSubring I S) (inclusionSumSubring I S s) :=
  sorry

end Ch7

end
