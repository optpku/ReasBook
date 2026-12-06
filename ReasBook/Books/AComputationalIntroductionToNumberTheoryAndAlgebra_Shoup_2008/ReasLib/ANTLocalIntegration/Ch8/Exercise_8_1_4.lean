/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_1_4_Bonferroni

/-!
# Exercise 8.1.4: Bonferroni's inequalities

Let `{A i}_{i ∈ ι}` be a finite family of events of a probability space `(Ω, μ)`, with `n = |ι|`.
For `m = 0, …, n` the source defines

  `α_m = ∑_{k=1}^{m} (-1)^{k-1} ∑_{J ⊆ ι, |J| = k} P[⋂_{j ∈ J} A_j]`

and `α = P[⋃_{i ∈ ι} A i]`, and asks to show that `α ≤ α_m` when `m` is odd and `α ≥ α_m` when
`m` is even. The reusable data owner `Bonferroni.sum μ A m` for `α_m`, together with its boundary
and endpoint companions, lives in `Ch8.Exercise_8_1_4_Bonferroni`; the two parity clauses are the
labelled source-facing theorems below.
-/

open MeasureTheory

public section

universe u v

namespace Bonferroni

/-- Exercise 8.1.4 (1). Bonferroni's inequality, upper bound: if `m` is odd then
`α ≤ α_m`, i.e. `μ.real (⋃ i, A i) ≤ Bonferroni.sum μ A m`. Here `A` is a finite family of
measurable events of a probability space `(Ω, μ)`. -/
theorem sum_odd_le {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {m : ℕ} (hm : Odd m) :
    μ.real (⋃ i, A i) ≤ sum μ A m := sorry

/-- Exercise 8.1.4 (2). Bonferroni's inequality, lower bound: if `m` is even then
`α ≥ α_m`, i.e. `Bonferroni.sum μ A m ≤ μ.real (⋃ i, A i)`. Here `A` is a finite family of
measurable events of a probability space `(Ω, μ)`. -/
theorem sum_even_ge {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) {m : ℕ} (hm : Even m) :
    sum μ A m ≤ μ.real (⋃ i, A i) := sorry

/-
Canonical reuse. The endpoint `α_n = α` is Mathlib's inclusion-exclusion identity
`MeasureTheory.measureReal_biUnion_eq_sum_powerset`, which identifies the real-valued measure of a
finite union with the alternating sum over the nonempty subsets; `MeasureTheory.Measure.real` /
`MeasureTheory.measureReal_def` supply the real-valued measure, and the discrete combinatorial
skeleton of the same alternating sum is `Finset.inclusion_exclusion_sum_biUnion`.
-/
#check @MeasureTheory.measureReal_biUnion_eq_sum_powerset
#check @MeasureTheory.Measure.real
#check @MeasureTheory.Measure.real_def
#check @Finset.inclusion_exclusion_sum_biUnion

end Bonferroni
