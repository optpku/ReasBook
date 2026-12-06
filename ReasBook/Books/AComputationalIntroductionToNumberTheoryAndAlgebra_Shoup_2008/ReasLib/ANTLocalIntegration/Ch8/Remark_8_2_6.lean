/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Data.Set.Lattice
public import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
# Remark 8.2.6: the partition identity for an event

Suppose `{ℬ i}_{i ∈ I}` is a finite, pairwise disjoint family of events whose union is `Ω`, and let
`𝒜` be an arbitrary event (measurable when its probability is evaluated). Since
`{𝒜 ∩ ℬ i}_{i ∈ I}` is again a pairwise disjoint family of events, with union `𝒜`, Boole's equality
(8.7) implies

`P[𝒜] = ∑_{i ∈ I} P[𝒜 ∩ ℬ i]` (eq. (8.9)).

The finite index set `I` is represented by a finite index type `ι`, and `Ω` by `Set.univ`. The
pairwise disjointness and the union of the intersections are derived facts, not hypotheses. The
measure-level theorem is the canonical owner; the `PMF`-valued theorem restores the source's
probability notation `P[·]` through `p.toMeasure`.
-/

open Function MeasureTheory ProbabilityTheory
open scoped BigOperators

@[expose] public section

universe u v

namespace ProbabilityTheory

/-- Remark 8.2.6: for a finite pairwise disjoint family of measurable events `ℬ` covering `Ω`,
Boole's equality (8.7) applied to the pairwise disjoint intersections `𝒜 ∩ ℬ i`, whose union is
`𝒜`, gives `μ 𝒜 = ∑ i, μ (𝒜 ∩ ℬ i)` (eq. (8.9)) for an arbitrary event `𝒜`. The intersection
family is pairwise disjoint (`Disjoint.mono` of the `ℬ`-disjointness along `Set.inter_subset_right`)
and its union is `𝒜` (from the covering hypothesis and `Set.inter_iUnion`); these are derived facts,
not hypotheses. `[IsFiniteMeasure μ]` records the probability-context finiteness and is not needed
for the identity itself. -/
theorem measure_eq_sum_measure_inter_of_iUnion_eq_univ {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsFiniteMeasure μ]
    (𝒜 : Set Ω) (ℬ : ι → Set Ω) (hdisj : Pairwise (Disjoint on ℬ))
    (hcov : ⋃ i, ℬ i = Set.univ) (hℬ : ∀ i, MeasurableSet (ℬ i)) (h𝒜 : MeasurableSet 𝒜) :
    μ 𝒜 = ∑ i, μ (𝒜 ∩ ℬ i) := sorry

/-- Probability form of Remark 8.2.6: in the source's probability notation, for a probability
mass function `p` on a finite sample space `Ω`, an arbitrary event `𝒜`, and a finite pairwise
disjoint family of events `ℬ` covering `Ω`, one has
`p.toMeasure 𝒜 = ∑ i, p.toMeasure (𝒜 ∩ ℬ i)` (eq. (8.9)), because the family `𝒜 ∩ ℬ i` is pairwise
disjoint with union `𝒜`. -/
theorem prob_eq_sum_prob_inter_of_iUnion_eq_univ {Ω : Type u} {ι : Type v}
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] [DecidableEq Ω] [Fintype Ω]
    [Fintype ι] (p : PMF Ω) (𝒜 : Set Ω) (ℬ : ι → Set Ω) (hdisj : Pairwise (Disjoint on ℬ))
    (hcov : ⋃ i, ℬ i = Set.univ) (hℬ : ∀ i, MeasurableSet (ℬ i)) (h𝒜 : MeasurableSet 𝒜) :
    p.toMeasure 𝒜 = ∑ i, p.toMeasure (𝒜 ∩ ℬ i) := sorry

end ProbabilityTheory
