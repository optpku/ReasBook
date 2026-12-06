/-
Authors: Yankun Wang
-/

module

public import Mathlib.MeasureTheory.Measure.Real

/-!
# Exercise 8.1.1: product of the measures of intersection and union

For all events `𝒜`, `ℬ` of a probability space `(Ω, μ)`, writing `P[S] = μ.real S` for the
probability of an event `S`, the product of the probabilities of the intersection and the union is
bounded by the product of the individual probabilities:

`P[𝒜 ∩ ℬ] * P[𝒜 ∪ ℬ] ≤ P[𝒜] * P[ℬ]`.

The source's events are measurable subsets of a probability space, so `𝒜`, `ℬ` carry
`MeasurableSet` side conditions and `μ` is a probability measure.
-/

open MeasureTheory

public section

universe u

namespace ProbabilityTheory

/-- Exercise 8.1.1. For all events `𝒜`, `ℬ` of a probability space `(Ω, μ)` one has
`P[𝒜 ∩ ℬ] * P[𝒜 ∪ ℬ] ≤ P[𝒜] * P[ℬ]`, i.e.
`μ.real (𝒜 ∩ ℬ) * μ.real (𝒜 ∪ ℬ) ≤ μ.real 𝒜 * μ.real ℬ`, where `μ.real` is the real-valued
measure `P[·]`. -/
theorem measureReal_inter_mul_union_le_mul {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {𝒜 ℬ : Set Ω} (h𝒜 : MeasurableSet 𝒜) (hℬ : MeasurableSet ℬ) :
    μ.real (𝒜 ∩ ℬ) * μ.real (𝒜 ∪ ℬ) ≤ μ.real 𝒜 * μ.real ℬ := sorry

/-
Canonical reuse. The algebraic core is Mathlib's union/intersection decomposition
`MeasureTheory.measureReal_union_add_inter'`, which rewrites `P[𝒜 ∪ ℬ]` in terms of
`P[𝒜] + P[ℬ] - P[𝒜 ∩ ℬ]`. The bounds `0 ≤ P[𝒜 ∩ ℬ]`, `P[𝒜 ∩ ℬ] ≤ P[𝒜]`, `P[𝒜 ∩ ℬ] ≤ P[ℬ]`
come from `MeasureTheory.measureReal_nonneg` and `MeasureTheory.measureReal_mono`, and the
normalization `P[univ] = 1` from `MeasureTheory.probReal_univ`, which yields `P[𝒜 ∪ ℬ] ≤ 1`.
-/
#check @MeasureTheory.measureReal_union_add_inter'
#check @MeasureTheory.Measure.real
#check @MeasureTheory.measureReal_mono
#check @MeasureTheory.probReal_univ

end ProbabilityTheory
