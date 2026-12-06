/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic

/-!
# Pairwise independence of a family of random variables

The independence hypothesis used in §8.6 of the source: a family `X : ι → Ω → S` of random
variables is *pairwise independent* with respect to `μ` when `X i` and `X j` are independent for
every two distinct indices `i ≠ j`. This is strictly weaker than the mutual independence
`ProbabilityTheory.iIndepFun` used elsewhere, and is the exact hypothesis of the `Theorem 8.6.1`
and `Theorem 8.6.2` collision analyses.

The general predicate is kept independent of the balls-and-bins experiment so that later items of
§8.6 and the event-level theory of `Ch8.Definition_8_2_4` can import it directly.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

universe u v w

/-- A family `X : ι → Ω → S` of random variables is *pairwise independent* with respect to `μ`
when `X i` and `X j` are independent for all distinct indices `i ≠ j`, i.e.
`∀ i j, i ≠ j → X i ⟂ᵢ[μ] X j`. This is the weak independence assumption of §8.6 and is strictly
weaker than the mutual independence `ProbabilityTheory.iIndepFun X μ`. -/
def RandomVariable.PairwiseIndependent {Ω : Type u} {ι : Type v} {S : Type w}
    [MeasurableSpace Ω] [MeasurableSpace S] (X : ι → Ω → S) (μ : Measure Ω) : Prop :=
  ∀ i j : ι, i ≠ j → ProbabilityTheory.IndepFun (X i) (X j) μ

namespace RandomVariable

variable {Ω : Type u} {ι : Type v} {S : Type w}
  [MeasurableSpace Ω] [MeasurableSpace S] {X : ι → Ω → S} {μ : Measure Ω}

/-- Specification of `RandomVariable.PairwiseIndependent`: it unfolds to independence
`X i ⟂ᵢ[μ] X j` for every pair of distinct indices. -/
theorem pairwiseIndependent_iff :
    PairwiseIndependent X μ ↔ ∀ i j : ι, i ≠ j → IndepFun (X i) (X j) μ := sorry

/-- Pairwise independence is inherited by restricting the index family to a finite set `J`, viewed
as the family `i ↦ X i.1` over `{i // i ∈ J}`. -/
theorem pairwiseIndependent_restrict (h : PairwiseIndependent X μ) (J : Finset ι) :
    PairwiseIndependent (fun i : {i : ι // i ∈ J} ↦ X i.1) μ := sorry

/-- Pairwise independence in the pointwise form of `IndepFun`: for distinct `i ≠ j`, the measure of
the intersection of the preimages of measurable sets factors as a product. -/
theorem pairwiseIndependent_measure_inter_eq_mul [IsZeroOrProbabilityMeasure μ]
    (h : PairwiseIndependent X μ) (i j : ι) (hij : i ≠ j) {s t : Set S}
    (hs : MeasurableSet s) (ht : MeasurableSet t) :
    μ (X i ⁻¹' s ∩ X j ⁻¹' t) = μ (X i ⁻¹' s) * μ (X j ⁻¹' t) := sorry

end RandomVariable
