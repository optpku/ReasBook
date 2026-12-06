/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_5_ConditionalDistribution

/-!
# Definition 8.3.5: the conditional distribution `P_{X | B}`

Let `X` be a random variable with image `S`, and let `B` be an event with `P[B] ≠ 0`. The
conditional distribution of `X` given `B` is the distribution of `X` relative to the conditional
distribution `P(· | B)`, i.e. the probability mass function `P_{X | B} : S → [0,1]` defined by
`P_{X | B}(s) = P[X = s | B]` for `s ∈ S`.

The owner `ProbabilityTheory.condDist X p B hB` (pushforward of `PMF.condPMF p B hB` along `X`)
lives in `Ch8/Definition_8_3_5_ConditionalDistribution.lean` together with its spec and companion
API. `P_{X | B}` is represented on all of `S` and assigns mass `0` off the image `Set.range X`,
so it is a sub-probability mass on `S`; this is recorded by `condDist_support_subset`, and the
point-mass formula is `condDist_apply`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

@[expose] public section

universe u

namespace ProbabilityTheory

variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [Fintype Ω]
  [MeasurableSpace S]

/-
Definition 8.3.5: the conditional distribution of `X` given `B` is the distribution of `X`
relative to the conditional distribution `P(· | B)` — the probability mass function
`P_{X | B} : S → [0,1]` on the image `S` of `X` with `P_{X | B}(s) = P[X = s | B]`. It is the
reusable owner `ProbabilityTheory.condDist`, the pushforward of `PMF.condPMF p B hB` along `X`.
-/
#check ProbabilityTheory.condDist

/-- Definition 8.3.5 (1): the point mass of the conditional distribution of `X` given `B` at `s`
is the conditional probability `P[X = s | B]`, computed as the sum of `P(ω | B) = P[B]⁻¹ · P(ω)`
over the sample points of the fiber `X⁻¹({s})` that lie in the event `B`. -/
theorem condDist_apply (X : Ω → S) (p : PMF Ω) (B : Set Ω) (hB : p.toMeasure B ≠ 0) (s : S) :
    condDist X p B hB s =
      ∑' ω : Ω, (rvEvent X s ∩ B).indicator (fun ω ↦ (p.toMeasure B)⁻¹ * p ω) ω := sorry

/-- Definition 8.3.5 (2): the conditional distribution of `X` given `B` is carried by the image
`S = Set.range X` of `X`; equivalently it assigns mass `0` off `Set.range X`. -/
theorem condDist_support_subset (X : Ω → S) (p : PMF Ω) (B : Set Ω) (hB : p.toMeasure B ≠ 0) :
    (condDist X p B hB).support ⊆ Set.range X := sorry

end ProbabilityTheory

end
