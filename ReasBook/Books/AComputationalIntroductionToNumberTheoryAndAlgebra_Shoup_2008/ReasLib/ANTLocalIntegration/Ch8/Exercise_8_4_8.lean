/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Exercise 8.4.8 (book Exercise 8.24): the law of total expectation over a finite cover

Let `ℬ` be an event with `P[ℬ] ≠ 0`, and let `{C i}_{i ∈ s}` be a finite, pairwise disjoint family
of events whose union *contains* `ℬ`. Generalizing the law of total expectation, for every
real-valued random variable `X`, writing `I* = {i ∈ s : P [ℬ ∩ C i] ≠ 0}`, we have

`E[X | ℬ] = ∑ i ∈ I*, E[X | ℬ ∩ C i] · P[C i | ℬ]`.

Here the conditional expectation is read as the Bochner integral `E[X | B] = ∫ ω, X ω ∂P[|B]`
against mathlib's conditioning owner `ProbabilityTheory.cond` (`P[· | ·]`), matching the convention
of the project's other expectation items; `P[C i | ℬ]` is `P[C i | ℬ] : ℝ≥0∞`, converted to the
real scalar by `ENNReal.toReal`. The source's enabling side conditions are made explicit: the
family is measurable and pairwise disjoint, `P[ℬ] ≠ 0` exactly where the source assumes it, `⋃ i ∈ s, C i`
contains `ℬ`, and `X` is integrable so that the conditional expectations are finite real numbers.
The sum is restricted to the non-null index set `I* = s.filter (fun i ↦ P (ℬ ∩ C i) ≠ 0)`, exactly
as the source writes it; summing over all of `s` would be false, because `P[C i | ℬ]` may be nonzero
while `E[X | ℬ ∩ C i]` is an integral against a genuinely null measure. This finite statement is the
source's Exercise 8.24; its countably infinite analogue is `Ch8.Exercise_8_12_2`.
-/

open MeasureTheory ProbabilityTheory Function
open scoped ProbabilityTheory ENNReal

noncomputable section

public section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type v}

/-- Exercise 8.4.8. Let `ℬ` be an event with `P[ℬ] ≠ 0` and let `{C i}_{i ∈ s}` be a finite,
pairwise disjoint family of measurable events with `ℬ ⊆ ⋃ i ∈ s, C i`. Then for every integrable
real-valued random variable `X`, with the non-null index set
`I* = s.filter (fun i ↦ P (ℬ ∩ C i) ≠ 0)`,

`E[X | ℬ] = ∑ i ∈ I*, E[X | ℬ ∩ C i] · P[C i | ℬ]`.

Written out: `∫ ω, X ω ∂P[|ℬ] = ∑ i ∈ I*, (∫ ω, X ω ∂P[|ℬ ∩ C i]) * (P[C i | ℬ]).toReal`. This is
the source's finite generalization of the law of total expectation; the finite/countable split
matches `Ch8.Exercise_8_12_2`, and the `I*` non-null restriction matches the sibling
`Ch8.Exercise_8_2_2`. -/
theorem condExp_eq_sum_condExp_mul_cond (C : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (C i)) (hdisj : (s : Set ι).PairwiseDisjoint C) {B : Set Ω}
    (hB0 : P B ≠ 0) (hBsub : B ⊆ ⋃ i ∈ s, C i) {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, X ω ∂P[|B])
      = ∑ i ∈ s.filter (fun i ↦ P (B ∩ C i) ≠ 0),
          (∫ ω, X ω ∂P[|B ∩ C i]) * (P[C i | B]).toReal :=
  sorry

end ProbabilityTheory

end

/-! Canonical mathlib owners reused by this item: the measure-level conditioning owner
`ProbabilityTheory.cond` with its application law `cond_apply` and product/intersection bridge
`cond_mul_eq_inter`; the probability-measure conditioning instance
`ProbabilityTheory.cond_isProbabilityMeasure`; and the disjoint-union Bochner integral owners
`MeasureTheory.integral_iUnion_fintype` and `MeasureTheory.integral_biUnion_finset`. -/
#check @ProbabilityTheory.cond
#check @ProbabilityTheory.cond_apply
#check @ProbabilityTheory.cond_mul_eq_inter
#check @ProbabilityTheory.cond_isProbabilityMeasure
#check @MeasureTheory.integral_iUnion_fintype
#check @MeasureTheory.integral_biUnion_finset
