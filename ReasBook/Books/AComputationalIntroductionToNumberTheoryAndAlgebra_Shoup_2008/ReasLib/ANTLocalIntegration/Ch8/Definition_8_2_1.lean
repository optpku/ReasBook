/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_2_2

/-!
# Definition 8.2.1: the conditional distribution given an event

For a probability mass function `P` on a sample space `Ω` and an event
`B : Set Ω` with `P[B] ≠ 0`, the conditional mass of an outcome `ω` given `B` is
`P(ω | B) = P(ω) / P[B]` when `ω ∈ B`, and `0` otherwise. Viewing `B` as fixed, the map
`ω ↦ P(ω | B)` is again a probability distribution on `Ω`, the conditional distribution
derived from `P` given `B`.

The canonical owner is `ProbabilityTheory.PMF.condPMF P B hB`, the derived probability mass
function on `Ω`; the two branches of the piecewise definition are
`PMF.condPMF_apply_of_mem` and `PMF.condPMF_apply_of_notMem`, and the claim that it is a
probability distribution is the instance `PMF.condPMF.instIsProbabilityMeasure`.
-/

open MeasureTheory ProbabilityTheory

namespace ProbabilityTheory

namespace PMF

public section

universe u

variable {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Countable Ω]

/-- Definition 8.2.1 (1): on the event `B`, the conditional mass `P(ω | B)` of an outcome `ω`
given `B` with `P[B] ≠ 0` is `P(ω) / P[B]`, expressed here about the canonical bundled
conditional distribution `ProbabilityTheory.PMF.condPMF P B hB` as multiplication by
`(P.toMeasure B)⁻¹`. -/
theorem condPMF_apply_of_mem_of_nonzero (P : PMF Ω) (B : Set Ω)
    (hB : P.toMeasure B ≠ 0) {ω : Ω} (hω : ω ∈ B) :
    condPMF P B hB ω = (P.toMeasure B)⁻¹ * P ω := sorry

/-- Definition 8.2.1 (2): off the event `B`, the conditional mass `P(ω | B)` of an outcome `ω`
given `B` with `P[B] ≠ 0` is `0`, again for the canonical bundled conditional distribution
`ProbabilityTheory.PMF.condPMF P B hB`. -/
theorem condPMF_apply_of_notMem_of_nonzero (P : PMF Ω) (B : Set Ω)
    (hB : P.toMeasure B ≠ 0) {ω : Ω} (hω : ω ∉ B) :
    condPMF P B hB ω = 0 := sorry

end

end PMF

end ProbabilityTheory
