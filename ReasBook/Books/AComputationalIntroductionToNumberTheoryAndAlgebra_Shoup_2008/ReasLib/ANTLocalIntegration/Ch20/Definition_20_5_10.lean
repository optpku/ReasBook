/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_10_FactorPairIndex

/-!
# Definition 20.5.10: `δᵢⱼ`, `Lᵢⱼ`, and `S = Σᵢⱼ Lᵢⱼ`

Source entry for the pipeline item labeled `Definition 20.5.10` (inside the proof of Theorem 20.7,
Shoup, *A Computational Introduction to Number Theory and Algebra*, §20.4.2). The random variable
`S` and the factor list `f₁, …, f_r` of `f` are those of Definition 20.5.9 and §20.4.2; `Hₙ` is the
block family at the start of iteration `n`, and `L` is the number of iterations.

`δᵢⱼ(h)` is `1` when both `fᵢ` and `fⱼ` divide `h` and `0` otherwise, and `Lᵢⱼ` is the largest
`n` with `1 ≤ n ≤ L` such that `fᵢ ∣ h` and `fⱼ ∣ h` for some `h ∈ Hₙ`. The source proves
`S = Σᵢⱼ Lᵢⱼ` by interchanging the sums in
`S = Σₙ Σ_{h ∈ Hₙ} Σ_{i,j} δᵢⱼ(h)`.

The concrete data owners and their companion API live in the sibling foundation
`Ch20.Definition_20_5_10_FactorPairIndex`, which later items of the Theorem 20.7 analysis import
directly: `EdFComplexity.factorSplitIndicator` (`δᵢⱼ`), `EdFComplexity.factorPairIndex` (`Lᵢⱼ`),
the spec lemmas `factorSplitIndicator_eq_one_iff`, `factorSplitIndicator_eq_zero_iff`,
`factorPairIndex_spec`, `factorPairIndex_eq_zero_iff`, `factorPairIndex_pos_iff`,
`factorPairIndex_le`, the block identity `sum_factorSplitIndicator_eq_omegaSqSum`, the exchange
`sum_factorSplitIndicator_comm`, and the main identity `omegaStepCount_eq_sum_factorPairIndex`.
This file records the label, the source's definitions, and the main identity as a thin bridge.
-/

open Polynomial

public section

namespace EdFComplexity

/-- Definition 20.5.10: for the factors `fᵢ, fⱼ` of `f` and a polynomial `h`, the indicator
`δᵢⱼ(h)` equals `1` if both `fᵢ` and `fⱼ` divide `h`, and `0` otherwise. -/
theorem factorSplitIndicator_eq_ite (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (fs : Fin r → R[X]) (i j : Fin r) (h : R[X]) :
    factorSplitIndicator R fs i j h = if fs i ∣ h ∧ fs j ∣ h then 1 else 0 :=
  factorSplitIndicator_apply R fs i j h

/-- Definition 20.5.10: `Lᵢⱼ` is the largest `n` with `1 ≤ n ≤ L` such that `fᵢ ∣ h` and
`fⱼ ∣ h` for some `h ∈ Hₙ`, with value `0` when no such iteration exists; it is bounded by `L`. -/
theorem factorPairIndex_bounded (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (i j : Fin r) :
    factorPairIndex R L H fs i j ≤ L :=
  factorPairIndex_le R L H fs i j

/-- Definition 20.5.10: for the random variable `S` and the quantities `Lᵢⱼ` associated with the
factors `f₁, …, f_r` of `f`, we have `S = Σᵢⱼ Lᵢⱼ`, where the sum is over all `i, j = 1, …, r`.
The intermediate equality `S = Σₙ Σ_{h ∈ Hₙ} Σ_{i,j} δᵢⱼ(h)` uses that each block element `h`
has exactly as many listed factors dividing it as its irreducible-factor count `ω(h)`, the
assumption recorded as `hcount`. -/
theorem omegaStepCount_eq_sum_factorPairIndex_source (R : Type u) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {r : ℕ} (L : ℕ) (H : Fin L → Finset R[X])
    (fs : Fin r → R[X]) (hrefine : RefiningFactorBlocks R H fs)
    (hcount : ∀ (n : Fin L) (h : R[X]), h ∈ H n →
      omegaFactors R h = (Finset.univ.filter fun i ↦ fs i ∣ h).card) :
    omegaStepCount R L H = ∑ i : Fin r, ∑ j : Fin r, factorPairIndex R L H fs i j :=
  omegaStepCount_eq_sum_factorPairIndex R L H fs hrefine
    (by simpa [divisorFactorCount_apply] using hcount)

end EdFComplexity
