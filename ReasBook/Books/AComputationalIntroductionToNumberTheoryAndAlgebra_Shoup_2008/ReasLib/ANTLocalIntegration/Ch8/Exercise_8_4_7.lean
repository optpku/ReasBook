/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_4
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_3

/-!
# Exercise 8.4.7 (book Exercise 8.23): the law of total expectation over a finite partition

Let `ℬ` be an event with `P[ℬ] ≠ 0` and let `{ℬ i}_{i ∈ s}` be a finite, pairwise disjoint family
of measurable events whose union is `ℬ`. With `I* = s.filter (fun i ↦ P (ℬ i) ≠ 0)`, for every
integrable real-valued random variable `X`,

`E[X | ℬ] * P[ℬ] = ∑ i ∈ I*, E[X | ℬ i] * P[ℬ i]`,

and if `E[X | ℬ i] ≤ α` for all `i ∈ I*`, then `E[X | ℬ] ≤ α`.

As in the sibling items `Ch8.Exercise_8_4_4`, `Ch8.Exercise_8_8`, and `Ch8.Exercise_8_12_2`,
conditional expectation is read as the Bochner integral `E[X | B] = ∫ ω, X ω ∂P[|B]` against
mathlib's conditioning measure `ProbabilityTheory.cond`, and probability weights are the real
measure `P.real`. The nonnull index set `I*` is the finite filter `s.filter (fun i ↦ P (B i) ≠ 0)`.

The source's base event is written as its own union `ℬ := ⋃ i ∈ s, B i`, so both clauses specialize
the union-equality owners `ProbabilityTheory.condExp_eq_sum_condExp_mul_cond_union` and
`ProbabilityTheory.condExp_le_of_forall_condExp_le_finset` from `Ch8.Exercise_8_4_4`; measurability
of the union follows from `hmeas` and is not a separate hypothesis.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

public section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type v}

/-- Exercise 8.4.7 (1). Let `{B i}_{i ∈ s}` be a finite, measurable, pairwise disjoint family of
events with `P[⋃ i ∈ s, B i] ≠ 0`, and let `X` be an integrable real-valued random variable. With
`I* = s.filter (fun i ↦ P (B i) ≠ 0)`,

`E[X | ⋃ i ∈ s, B i] * P[⋃ i ∈ s, B i] = ∑ i ∈ I*, E[X | B i] * P[B i]`,

i.e. `(∫ ω, X ω ∂P[|⋃ i ∈ s, B i]) * P.real (⋃ i ∈ s, B i)
= ∑ i ∈ I*, (∫ ω, X ω ∂P[|B i]) * P.real (B i)`. This is the union-form specialization of
`ProbabilityTheory.condExp_eq_sum_condExp_mul_cond_union` from `Ch8.Exercise_8_4_4`. -/
theorem condExp_mul_measure_eq_sum_condExp_mul_measure_of_iUnion {B : ι → Set Ω}
    (s : Finset ι) (hmeas : ∀ i ∈ s, MeasurableSet (B i)) (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hB0 : P (⋃ i ∈ s, B i) ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, X ω ∂P[|⋃ i ∈ s, B i]) * P.real (⋃ i ∈ s, B i)
      = ∑ i ∈ Finset.filter (fun i ↦ P (B i) ≠ 0) s, (∫ ω, X ω ∂P[|B i]) * P.real (B i) :=
  sorry

/-- Exercise 8.4.7 (2). With the same hypotheses as the weighted identity
(`{B i}_{i ∈ s}` finite, measurable, pairwise disjoint, `P[⋃ i ∈ s, B i] ≠ 0`, and `X` integrable),
if `E[X | B i] ≤ α` for every `i ∈ I* = s.filter (fun i ↦ P (B i) ≠ 0)`, then
`E[X | ⋃ i ∈ s, B i] ≤ α`. This is the union-form specialization of
`ProbabilityTheory.condExp_le_of_forall_condExp_le_finset` from `Ch8.Exercise_8_4_4`: the weights
`P.real (B i)` are nonnegative with total `P.real (⋃ i ∈ s, B i) ≠ 0`, so the weighted average
bound transfers to `∫ ω, X ω ∂P[|⋃ i ∈ s, B i]`. -/
theorem condExp_le_of_forall_condExp_le_of_iUnion {B : ι → Set Ω}
    (s : Finset ι) (hmeas : ∀ i ∈ s, MeasurableSet (B i)) (hdisj : (s : Set ι).PairwiseDisjoint B)
    (hB0 : P (⋃ i ∈ s, B i) ≠ 0) {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ}
    (hα : ∀ i ∈ Finset.filter (fun i ↦ P (B i) ≠ 0) s, (∫ ω, X ω ∂P[|B i]) ≤ α) :
    (∫ ω, X ω ∂P[|⋃ i ∈ s, B i]) ≤ α :=
  sorry

end ProbabilityTheory

end

/-! Canonical mathlib owners reused by this item: the measure-level conditioning owner
`ProbabilityTheory.cond` with its application law `cond_apply` and product/intersection bridge
`cond_mul_eq_inter`; the probability-measure conditioning fact
`ProbabilityTheory.cond_isProbabilityMeasure`; the real measure `Measure.real`; and the
disjoint-union Bochner integral owners `MeasureTheory.integral_biUnion_finset` and
`MeasureTheory.setIntegral_union`. -/
#check @ProbabilityTheory.cond
#check @ProbabilityTheory.cond_apply
#check @ProbabilityTheory.cond_mul_eq_inter
#check @ProbabilityTheory.cond_isProbabilityMeasure
#check @MeasureTheory.Measure.real
#check @MeasureTheory.integral_biUnion_finset
#check @MeasureTheory.setIntegral_union

-- The preceding fragment is the end of printed Exercise 8.22.
#check @ProbabilityTheory.variance_zero_one_le_quarter
