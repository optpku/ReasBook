/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2_Measure
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_10_1
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import all AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_11_2_Mass

/-!
# Boole's inequality for an infinite sequence of events

For a probability mass function `p : PMF Ω` and a sequence of events `𝒜 : ℕ → Set Ω`, the
probability of the union `⋃ i, 𝒜 i` is at most the sum of the probabilities of the `𝒜 i`, with
equality when the sequence is pairwise disjoint. The source indexes the sequence by `i ≥ 1`; the
statements here reindex it by `ℕ`, which leaves the union and the series unchanged.

In §8.11 the source works with a countably infinite sample space
(`Ch8.Definition_8_11_1.CountablyInfinite Ω`), on which a distribution is automatically discrete
(`ProbabilityTheory.PMF.isDiscrete_of_countablyInfinite`). The countably infinite setting is
recorded by the companion
`eventProbability_iUnion_eq_tsum_of_countablyInfinite_of_pairwiseDisjoint`; the main clauses hold
for an arbitrary `p : PMF Ω`. Clause (ii) needs `Set.PairwiseDisjoint Set.univ 𝒜` and measurable
events `𝒜 i` with respect to a `MeasurableSpace Ω`, which supplies countable additivity; the
measurable space is an explicit typeclass context rather than a hypothesis on the source data.
-/

public section

universe u

open scoped ENNReal

namespace Ch8

/-- Theorem 8.11.1 (1): Boole's inequality (printed as Theorem 8.39 in the source), for a
sequence of events `𝒜 : ℕ → Set Ω` on a probability space `p : PMF Ω`,
`P[⋃ i, 𝒜 i] ≤ ∑' i, P[𝒜 i]`. No measurability of the events is needed. -/
theorem eventProbability_iUnion_le {Ω : Type u} (p : PMF Ω) (𝒜 : ℕ → Set Ω) :
    eventProbability p (⋃ i, 𝒜 i) ≤ ∑' i, eventProbability p (𝒜 i) := by
      change p.toOuterMeasure (⋃ i, 𝒜 i) ≤ ∑' i, p.toOuterMeasure (𝒜 i)
      exact MeasureTheory.measure_iUnion_le 𝒜

/-- Theorem 8.11.1 (2) (printed as Theorem 8.39 in the source). Let `𝒜 : ℕ → Set Ω` be a pairwise
disjoint infinite sequence of events, `Set.PairwiseDisjoint Set.univ 𝒜`, of a distribution
`p : PMF Ω`. Then the probability of the union is the sum of the probabilities,
`P[⋃ i, 𝒜 i] = ∑' i, P[𝒜 i]`. Measurability of the events `𝒜 i` is the only side condition,
needed for the countable additivity of `p.toOuterMeasure`. -/
theorem eventProbability_iUnion_eq_tsum_of_pairwiseDisjoint {Ω : Type u} [MeasurableSpace Ω]
    (p : PMF Ω) (𝒜 : ℕ → Set Ω) (hdisj : Set.PairwiseDisjoint Set.univ 𝒜)
    (hmeas : ∀ i, MeasurableSet (𝒜 i)) :
    eventProbability p (⋃ i, 𝒜 i) = ∑' i, eventProbability p (𝒜 i) := by
      change p.toOuterMeasure (⋃ i, 𝒜 i) = ∑' i, p.toOuterMeasure (𝒜 i)
      have hd : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)) :=
        fun i j hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      calc
        _ = p.toMeasure (⋃ i, 𝒜 i) :=
          (p.toMeasure_apply_eq_toOuterMeasure_apply (MeasurableSet.iUnion hmeas)).symm
        _ = ∑' i, p.toMeasure (𝒜 i) := MeasureTheory.measure_iUnion hd hmeas
        _ = _ := tsum_congr fun i => p.toMeasure_apply_eq_toOuterMeasure_apply (hmeas i)

/-- Companion of Theorem 8.11.1 (2) in the shape of the §8.11 setting: for a countably infinite
sample space `Ω`, (`hΩ : Definition_8_11_1.CountablyInfinite Ω`), a distribution `p : PMF Ω` and a
pairwise disjoint sequence of measurable events, `P[⋃ i, 𝒜 i] = ∑' i, P[𝒜 i]`. The countably
infinite hypothesis is an explicit parameter; no enumerating data occurs in the statement. -/
theorem eventProbability_iUnion_eq_tsum_of_countablyInfinite_of_pairwiseDisjoint {Ω : Type u}
    [MeasurableSpace Ω] (hΩ : Definition_8_11_1.CountablyInfinite Ω) (p : PMF Ω)
    (𝒜 : ℕ → Set Ω)
    (hdisj : Set.PairwiseDisjoint Set.univ 𝒜) (hmeas : ∀ i, MeasurableSet (𝒜 i)) :
    eventProbability p (⋃ i, 𝒜 i) = ∑' i, eventProbability p (𝒜 i) := eventProbability_iUnion_eq_tsum_of_pairwiseDisjoint p 𝒜 hdisj hmeas

/-- Measure-level form of Boole's inequality, the bridge to `MeasureTheory.measure_iUnion_le`:
for `p : PMF Ω` on a measurable space and any sequence of events `𝒜 : ℕ → Set Ω`,
`p.toMeasure (⋃ i, 𝒜 i) ≤ ∑' i, p.toMeasure (𝒜 i)`. -/
theorem eventProbability_toMeasure_iUnion_le {Ω : Type u} [MeasurableSpace Ω] (p : PMF Ω)
    (𝒜 : ℕ → Set Ω) : p.toMeasure (⋃ i, 𝒜 i) ≤ ∑' i, p.toMeasure (𝒜 i) := by
      exact MeasureTheory.measure_iUnion_le 𝒜

/-- Measure-level form of Boole's equality, the bridge to `MeasureTheory.measure_iUnion`: for
`p : PMF Ω` on a measurable space and a pairwise disjoint sequence of measurable events
`𝒜 : ℕ → Set Ω`, `p.toMeasure (⋃ i, 𝒜 i) = ∑' i, p.toMeasure (𝒜 i)`. Measurability is required
by the countable additivity underlying both the discrete and this measure-level statement. -/
theorem eventProbability_toMeasure_iUnion_eq_tsum_of_pairwiseDisjoint {Ω : Type u}
    [MeasurableSpace Ω] (p : PMF Ω) (𝒜 : ℕ → Set Ω) (hdisj : Set.PairwiseDisjoint Set.univ 𝒜)
    (hmeas : ∀ i, MeasurableSet (𝒜 i)) :
    p.toMeasure (⋃ i, 𝒜 i) = ∑' i, p.toMeasure (𝒜 i) := by
      have hd : Pairwise (fun i j => Disjoint (𝒜 i) (𝒜 j)) :=
        fun i j hij => hdisj (Set.mem_univ i) (Set.mem_univ j) hij
      exact MeasureTheory.measure_iUnion hd hmeas

-- Canonical mathlib owners of the two clauses stated above.
#check @MeasureTheory.measure_iUnion_le
#check @MeasureTheory.measure_iUnion
#check @Ch8.eventProbability

end Ch8

end
