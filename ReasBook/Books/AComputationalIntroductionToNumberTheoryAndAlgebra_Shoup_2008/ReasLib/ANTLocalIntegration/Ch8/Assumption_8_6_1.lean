/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Theorem_8_6_1

/-!
# `Assumption 8.6.1`: pairwise independence in the balls-and-bins experiment

The source assumes that the family `{X i}_{i ∈ I}` of bin choices of §8.6 is *pairwise independent*,
a strictly weaker condition than mutual independence, and estimates the collision probability
`P[𝒞]` and the expected maximum load `E[M]` under this weaker assumption.

The reusable predicate `RandomVariable.PairwiseIndependent` and its spec/restriction API live in
`Ch8.Assumption_8_6_1_Independence`. The experiment hypothesis of `Theorem 8.6.1` is imported
from its source owner. This file records the source-facing specializations: the
experiment hypothesis `BallsAndBins.Setup.IsPairwiseIndependent` of `Theorem 8.6.1` is exactly the
general predicate at the experiment's own measure `B.P`, and pairwise independence of variables is
the event-level independence of the preimage events `X i ⁻¹' s`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u

namespace RandomVariable

variable {Ω : Type u} [MeasurableSpace Ω]

/-- `Assumption 8.6.1`. In the balls-and-bins experiment `B` of §8.6, the hypothesis that the bin
choices `{B.X i}_{i ∈ B.I}` are pairwise independent under the probability measure `B.P` (the weak
independence assumption adopted throughout the section, strictly weaker than mutual independence of
the family) is exactly `RandomVariable.PairwiseIndependent B.X B.P`: `B.X i ⟂ᵢ[B.P] B.X j` for all
distinct balls `i ≠ j`. -/
theorem pairwise_indep_def (B : BallsAndBins.Setup Ω) :
    B.IsPairwiseIndependent ↔ PairwiseIndependent B.X B.P := sorry

/-- Pairwise independence of the family `X` implies independence of the preimage events
`{ω | X i ω ∈ s}` and `{ω | X j ω ∈ t}` for every distinct `i ≠ j` and measurable `s` and `t`:
`IndepSet (X i ⁻¹' s) (X j ⁻¹' t) μ`. This is the forward direction of
`ProbabilityTheory.indepFun_iff_indepSet_preimage` applied to the pair `X i`, `X j`. -/
theorem pairwiseIndependent_indepSet_preimage
    {ι : Type*} {S : Type*} [MeasurableSpace S] {X : ι → Ω → S} {μ : Measure Ω}
    [IsZeroOrProbabilityMeasure μ] (hmeas : ∀ i, Measurable (X i))
    (i j : ι) (hij : i ≠ j) {s t : Set S} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    PairwiseIndependent X μ → IndepSet (X i ⁻¹' s) (X j ⁻¹' t) μ := sorry

end RandomVariable
