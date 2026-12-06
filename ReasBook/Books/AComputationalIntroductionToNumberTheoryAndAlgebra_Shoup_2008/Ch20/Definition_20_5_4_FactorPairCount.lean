/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_10_FactorPairIndex

/-!
# Counting the witnesses of a pair index `Lᵢⱼ`

Reusable foundation for `Ch20/Definition_20_5_4.lean` (source Definition 20.5.4, inside the proof
of Theorem 20.7, Shoup, *A Computational Introduction to Number Theory and Algebra*).

For a fixed factor pair `(i, j)`, the source identity

`Σₙ Σ_{h ∈ Hₙ} δᵢⱼ(h) = Lᵢⱼ`

holds with `δᵢⱼ = EdFComplexity.factorSplitIndicator` and `Lᵢⱼ = EdFComplexity.factorPairIndex`:
each iteration contributes the number of its pair-divisible block elements, and `Lᵢⱼ` is the last
iteration carrying such an element (with value `0` when there is none), so the iterated sum counts
`Lᵢⱼ` witnesses in total. The companion `sum_factorSplitIndicator_eq_factorPairIndexBlock` is the
normal form of `δᵢⱼ`, and `factorPairIndex_eq_zero_of_no_witness` records the degenerate case used
when no block carries a pair-divisible element.
-/

open Polynomial

public section

namespace EdFComplexity

/-- Definition 20.5.4 (per pair): for a fixed pair `(i, j)`, the iterated sum of the indicators
`δᵢⱼ` over the iterations and their block elements equals `Lᵢⱼ`. -/
theorem sum_factorSplitIndicator_eq_factorPairIndex (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) (hrefine : RefiningFactorBlocks R H fs) :
    (∑ n : Fin L, ∑ h ∈ H n, factorSplitIndicator R fs i j h) =
      factorPairIndex R L H fs i j :=
  sorry

/-- The iterated sum of the indicators `δᵢⱼ` in the expanded normal form of `δᵢⱼ`. -/
theorem sum_factorSplitIndicator_eq_factorPairIndexBlock (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    (∑ n : Fin L, ∑ h ∈ H n, factorSplitIndicator R fs i j h) =
      ∑ n : Fin L, ∑ h ∈ H n, if fs i ∣ h ∧ fs j ∣ h then 1 else 0 :=
  sorry

/-- If no iteration carries an element divisible by both `fᵢ` and `fⱼ`, then `Lᵢⱼ = 0`. -/
theorem factorPairIndex_eq_zero_of_no_witness (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r)
    (h : ∀ (n : Fin L) (h : R[X]), h ∈ H n → ¬(fs i ∣ h ∧ fs j ∣ h)) :
    factorPairIndex R L H fs i j = 0 :=
  sorry

end EdFComplexity
