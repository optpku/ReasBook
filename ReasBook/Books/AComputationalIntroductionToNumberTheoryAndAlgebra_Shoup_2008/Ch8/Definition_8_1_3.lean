/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_1_3_EventMass

/-!
# Definition 8.1.3: events and their probability

An event is a subset `𝒜` of the sample space `Ω`, and the probability of `𝒜` is defined to be
`P[𝒜] := ∑_{ω ∈ 𝒜} P(ω)` (eq. (8.2)). The sample space is finite, so a source event is
represented by `A : Finset Ω`, and `P` by a probability mass function `p : PMF Ω` (Definition
8.1.1). The reusable owner of the event mass is `ProbabilityTheory.eventMass`, together with its
finite-sum and measure companions below.
-/

open scoped BigOperators

open ProbabilityTheory

/-- Definition 8.1.3 (eq. (8.2)): the probability of a finite event `A` of the sample space `Ω`
under the distribution `p` is the sum `P[A] = ∑ ω ∈ A, P(ω)` of the point probabilities. This is
the item's main labeled entry; the reusable owner is `eventMass` from
`Ch8/Definition_8_1_3_EventMass.lean`. -/
public theorem eventMass_finite_sum {Ω : Type u} (p : PMF Ω) (A : Finset Ω) :
    eventMass p A = ∑ ω ∈ A, p ω := sorry

@[expose] public section

namespace ProbabilityTheory

/-- Definition 8.1.3, real-valued reading: when every point mass on the finite event `A` is
finite, the real probability of `A` is the sum of the real-valued point probabilities, so
`P[A] = ∑ ω ∈ A, P(ω)` holds in `ℝ` as well. -/
theorem eventMass_toReal {Ω : Type u} (p : PMF Ω) (A : Finset Ω) (h : ∀ ω ∈ A, p ω ≠ ⊤) :
    (eventMass p A).toReal = ∑ ω ∈ A, (p ω).toReal := sorry

/-- Definition 8.1.3, atomic-event case: the probability of the one-point event `{ω}` is the point
probability `P(ω)`. -/
theorem eventMass_singleton {Ω : Type u} (p : PMF Ω) (ω : Ω) :
    eventMass p {ω} = p ω := sorry

/-- Definition 8.1.3, fiber-sum form for a random variable: on a finite sample space, the point
probability `(p.map f) b` of the value `b` under the law `p.map f` of `f` is the sum
`∑_{ω ∈ f⁻¹({b})} P(ω)` of the point masses over the fiber `{ω | f ω = b}`. This is the source's
own eq. (8.2) applied to the event `f = b`. -/
theorem eventMass_map_eq_sum {Ω β : Type u} [Fintype Ω] [DecidableEq β] (p : PMF Ω)
    (f : Ω → β) (b : β) :
    (∑ ω : Ω, if f ω = b then p ω else 0) = (p.map f) b := sorry

/-- Definition 8.1.3, fiber-sum form in the event language: the mass of the event
`A = {ω | f ω = b}` is the sum `∑_{ω ∈ f⁻¹({b})} P(ω)` of the point probabilities over the fiber
of `f` at `b`, so the event mass of the fiber of a random variable is computed by eq. (8.2). -/
theorem eventMass_fiber {Ω β : Type u} [Fintype Ω] [DecidableEq β] (p : PMF Ω)
    (f : Ω → β) (b : β) :
    eventMass p (Finset.univ.filter (fun ω : Ω ↦ f ω = b)) = (p.map f) b := sorry

/-- Definition 8.1.3, measure-layer bridge: for a measurable singleton space, the finite event
mass agrees with the probability measure `PMF.toMeasure`. -/
theorem eventMass_eq_toMeasure {Ω : Type u} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (p : PMF Ω) (A : Finset Ω) :
    eventMass p A = p.toMeasure (A : Set Ω) := sorry

end ProbabilityTheory

/-
Reuse block for Definition 8.1.3: the canonical mathlib owners of finite event mass are
`PMF.toOuterMeasure` with the finite-sum formula `PMF.toOuterMeasure_apply_finset`, the measure
layer `PMF.toMeasure` with `PMF.toMeasure_apply_finset`, and the finite `toReal` distribution law
`ENNReal.toReal_sum`. The finite event `A` is a `Finset Ω` whose coercion `↑A` is a subset of `Ω`.
-/
#check @PMF.toOuterMeasure
#check @PMF.toOuterMeasure_apply_finset
#check @PMF.toMeasure
#check @PMF.toMeasure_apply_finset
#check @ENNReal.toReal_sum
