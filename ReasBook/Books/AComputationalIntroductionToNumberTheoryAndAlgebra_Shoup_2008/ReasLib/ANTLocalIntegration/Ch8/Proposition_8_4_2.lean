/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_4_1
public import Mathlib.Probability.ConditionalProbability

/-!
# Proposition 8.4.2: conditional expectation grouped by the values of `X`

Let `P` be a finite probability distribution on `Ω`, let `B` be an event with `P[B] ≠ 0`, and let
`X : Ω → ℝ` be a real-valued random variable. With the chapter's convention
`E[X | B] = ∫ ω, X ω ∂P[|B]` (Definition 8.4.1 applied to the conditional probability `P[· | B]`),
Proposition 8.4.2 is equation (8.23): grouping the conditional expectation according to the value
`s = X(ω)` gives

`E[X | B] = ∑_{s ∈ S} s * P[X = s | B]`,

where `S` is the image of `X` and `P[X = s | B] = P[rvEvent X s | B]` is the conditional mass of the
event `X = s`. This is the conditional analogue of Remark 8.4.1's identity (8.19); the image `S` is
written as the concrete finset `(Set.univ.image X).toFinset`, and the conditional law is mathlib's
`P[· | B] = ProbabilityTheory.cond P.toMeasure B`. Since `Ω` is finite, no integrability hypothesis
is needed.
-/

open MeasureTheory ProbabilityTheory
open scoped BigOperators ProbabilityTheory

noncomputable section

public section

universe u

namespace ProbabilityTheory

namespace PMF

variable {Ω : Type u} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]

/-- Proposition 8.4.2, equation (8.23): for a finite probability distribution `p : PMF Ω`, an event
`B` with `p.toMeasure B ≠ 0`, and a real-valued random variable `X : Ω → ℝ` with image `S`, the
conditional expectation `E[X | B] = ∫ ω, X ω ∂p.toMeasure[|B]` equals `∑_{s ∈ S} s * P[X = s | B]`,
with `S = (Set.univ.image X).toFinset` and
`P[X = s | B] = ProbabilityTheory.cond p.toMeasure B (rvEvent X s)`. -/
theorem condExpectation_eq_sum_image (p : PMF Ω) (X : Ω → ℝ) {B : Set Ω}
    (hBmeas : MeasurableSet B) (hB : p.toMeasure B ≠ 0) :
    ∫ ω, X ω ∂p.toMeasure[|B]
      = ∑ s ∈ (Set.univ.image X).toFinset,
          s * (ProbabilityTheory.cond p.toMeasure B (rvEvent X s)).toReal := sorry

/-- Conditional analogue of `PMF.expectation_eq_sum_fiberwise`: on a finite sample space, the
image-indexed conditional sum of equation (8.23) is the sample-space weighted sum
`∑ ω, X ω * ((p.toMeasure B)⁻¹ * p ω).toReal` taken against the conditional probability
`p.toMeasure[|B]`, whose density at `ω` is `(p.toMeasure B)⁻¹ * p ω`. -/
theorem condExpectation_eq_sum_fiberwise (p : PMF Ω) (X : Ω → ℝ) {B : Set Ω}
    (hBmeas : MeasurableSet B) (hB : p.toMeasure B ≠ 0) :
    ∫ ω, X ω ∂p.toMeasure[|B] =
      ∑ ω : Ω, B.indicator (fun a ↦ X a * ((p.toMeasure B)⁻¹ * p a).toReal) ω := sorry

/-- The law of total expectation for a finite partition into positive-probability events. -/
theorem expectation_eq_sum_condExpectation_mul_prob {ι : Type*} [Fintype ι]
    (p : PMF Ω) (X : Ω → ℝ) (B : ι → Set Ω)
    (hDisjoint : Pairwise fun i j ↦ Disjoint (B i) (B j)) (hCover : ⋃ i, B i = Set.univ)
    (hB : ∀ i, p.toMeasure (B i) ≠ 0) :
    (∫ ω, X ω ∂p.toMeasure) =
      ∑ i, (∫ ω, X ω ∂p.toMeasure[|B i]) * (p.toMeasure (B i)).toReal := by sorry

end PMF

end ProbabilityTheory
