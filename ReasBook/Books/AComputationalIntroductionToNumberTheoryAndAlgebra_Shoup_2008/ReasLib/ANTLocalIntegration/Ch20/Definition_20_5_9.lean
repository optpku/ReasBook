/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch20.Definition_20_5_9_OmegaCount

/-!
# Definition 20.5.9: the irreducible-factor count `ω(h)` and the step count `S`

Source entry for the pipeline item labeled `Definition 20.5.9` (inside §20.4.2 "Factoring
polynomials: the Cantor–Zassenhaus algorithm", Shoup, *A Computational Introduction to Number
Theory and Algebra*; the definition is made in the proof of Theorem 20.7).

For each polynomial `h` dividing `f`, `ω(h)` is the number of irreducible factors of `h`, and the
step count (source "random variable")

`S := Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`

sums the squares of these counts over the partial-factorization blocks `Hₙ` of the `L` iterations of
the main loop of Algorithm EDF.

The concrete data owners `EdFComplexity.omegaFactors` (the count `ω`) and
`EdFComplexity.omegaStepCount` (the step count `S`, together with the inner block sum
`EdFComplexity.omegaSqSum`) and their companion API live in the sibling foundation
`Ch20.Definition_20_5_9_OmegaCount`, which later §20.4.2/§20.5 items (Theorem 20.7's `E[S] = O(r²)`
analysis, Exercise 20.5.3, Remark 20.5.6) import directly. This file is the thin source-facing
entry: it records the label and the formulas and re-exposes both quantities through a specialization
to the source's coefficient field `F`.
-/

open Polynomial

public section

namespace EdFComplexity

-- Definition 20.5.9: for each polynomial `h` dividing `f`, define `ω(h)` to be the number of
-- irreducible factors of `h`. (Shoup, §20.4.2, proof of Theorem 20.7.)
#check EdFComplexity.omegaFactors

-- Definition 20.5.9: define the step count (source "random variable")
-- `S := Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`. (Shoup, §20.4.2, proof of Theorem 20.7.)
#check EdFComplexity.omegaStepCount

/-- Definition 20.5.9 (1), specialized to the source's coefficient field: for a field `F`, `ω(h)` is
the number of irreducible factors of the polynomial `h ∈ F[X]`, i.e.
`EdFComplexity.omegaFactorsField F h = EdFComplexity.omegaFactors F h`. -/
noncomputable abbrev omegaFactorsField (F : Type u) [Field F] (h : F[X]) : ℕ :=
  omegaFactors F h

/-- Definition 20.5.9 (2), specialized to the source's coefficient field: for a field `F`, the inner
block sum `Σ_{h ∈ H} ω(h)²` of the step count `S` over one block family `H ⊆ F[X]`. -/
noncomputable abbrev omegaSqSumField (F : Type u) [Field F] (H : Finset F[X]) : ℕ :=
  omegaSqSum F H

/-- Definition 20.5.9 (3), specialized to the source's coefficient field: the step count (source
"random variable") `S := Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`, with the run data the loop length `L` and
the block family `H : Fin L → Finset F[X]` giving the value of the source sequence `Hₙ` (a random
variable, with `H₁ = {f}`) at the start of each of the `L` iterations of Algorithm EDF. -/
noncomputable abbrev omegaStepCountField (F : Type u) [Field F] (L : ℕ)
    (H : Fin L → Finset F[X]) : ℕ :=
  omegaStepCount F L H

/-- Definition 20.5.9: the labeled formula for the step count,
`S = Σ_{n=1}^{L} Σ_{h ∈ Hₙ} ω(h)²`, over the source's coefficient field `F`, the value `H n` being
the source random variable `Hₙ` at the start of iteration `n`. -/
theorem omegaStepCountField_eq_sum (F : Type u) [Field F] (L : ℕ)
    (H : Fin L → Finset F[X]) :
    omegaStepCountField F L H =
      ∑ n : Fin L, ∑ h ∈ H n, (omegaFactorsField F h) ^ 2 :=
  sorry

/-- Definition 20.5.9: on the zero polynomial the concrete count is `ω(0) = 0`. The source applies
`ω` only to divisors `h` of the monic positive-degree `f`, hence to nonzero `h`, where this count is
the number of irreducible factors; downstream statements on `f` should carry the hypotheses
`0 < f.natDegree` (or `f ≠ 0`) and `h ∣ f`. -/
theorem omegaFactorsField_zero (F : Type u) [Field F] :
    omegaFactorsField F 0 = 0 :=
  sorry

end EdFComplexity
