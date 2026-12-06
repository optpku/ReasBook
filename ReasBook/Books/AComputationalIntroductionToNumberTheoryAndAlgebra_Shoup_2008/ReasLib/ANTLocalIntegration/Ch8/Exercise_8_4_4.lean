/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_4_8

/-!
# Exercise 8.4.4 (book Exercise 8.23): the law of total expectation over a finite partition

Let `ℬ` be an event with `P[ℬ] ≠ 0`, and let `{ℬ i}_{i ∈ s}` be a finite, pairwise disjoint
family of events whose union is `ℬ`. Writing `I* = {i ∈ s : P[ℬ i] ≠ 0}` (the source's index
set), for every
integrable real-valued random variable `X` we have

`E[X | ℬ] · P[ℬ] = ∑ i ∈ I*, E[X | ℬ i] · P[ℬ i]`,

as in the source, and in divided form `E[X | ℬ] = ∑ i ∈ I*, E[X | ℬ i] · P[ℬ i | ℬ]` once
`P[ℬ] ≠ 0` is used. If `E[X | ℬ i] ≤ α` for every `i ∈ I*`, then `E[X | ℬ] ≤ α`.

Conditional expectations are read as Bochner integrals `E[X | B] = ∫ ω, X ω ∂P[|B]` against
mathlib's conditioning owner `ProbabilityTheory.cond`, and `P[C | B]` is `(P[C | B]).toReal`; `X`
is integrable so that all conditional expectations are finite real numbers. The reusable
cover-form owner (with `ℬ ⊆ ⋃ i ∈ s, ℬ i` in place of the union equality) is
`ProbabilityTheory.condExp_eq_sum_condExp_mul_cond` from `Ch8.Exercise_8_4_8`; the source's union
equality implies that inclusion hypothesis, and the `I*` filter below is the exact image of the
source's non-null index set. The identity is exported as the union-equality specialization
`ProbabilityTheory.condExp_eq_sum_condExp_mul_cond_union`, and the bound clause as the finite
`ProbabilityTheory.condExp_le_of_forall_condExp_le_finset` (its countable analogue is
`ProbabilityTheory.condExp_le_of_forall_condExp_le` in `Ch8.Exercise_8_12_2`).
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

public section

universe u v

namespace ProbabilityTheory

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ι : Type v}

/-- Exercise 8.4.4 (1). Let `ℬ` be an event with `P[ℬ] ≠ 0` and let `{ℬ i}_{i ∈ s}` be a finite,
pairwise disjoint family of measurable events whose union is `ℬ`. Then for every integrable
real-valued random variable `X`, with the non-null index set `I* = s.filter (fun i ↦ P (ℬ i) ≠ 0)`,
`E[X | ℬ] · P[ℬ] = ∑ i ∈ I*, E[X | ℬ i] · P[ℬ i]`, written out as
`(∫ ω, X ω ∂P[|ℬ]) * (P ℬ).toReal
  = ∑ i ∈ I*, (∫ ω, X ω ∂P[|ℬ i]) * (P (ℬ i)).toReal`.
Since `P[ℬ] ≠ 0` makes `(P ℬ).toReal` multiplication invertible, this is equivalent to the
divided form `E[X | ℬ] = ∑ i ∈ I*, E[X | ℬ i] · P[ℬ i | ℬ]` of the reusable cover owner
`ProbabilityTheory.condExp_eq_sum_condExp_mul_cond` in `Ch8.Exercise_8_4_8`, applied with the
source's "union is `ℬ`" hypothesis transported along `hunion.le`. That cover-form owner
`ProbabilityTheory.condExp_eq_sum_condExp_mul_cond` is the reusable source of this statement; the
declaration below is its union-equality specialization, named
`condExp_eq_sum_condExp_mul_cond_union` to avoid clashing with the owner's leaf name. -/
theorem condExp_eq_sum_condExp_mul_cond_union (Bi : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (Bi i)) (hdisj : (s : Set ι).PairwiseDisjoint Bi)
    {B : Set Ω} (hBmeas : MeasurableSet B) (hB0 : P B ≠ 0)
    (hunion : ⋃ i ∈ s, Bi i = B) {X : Ω → ℝ} (hX : Integrable X P) :
    (∫ ω, X ω ∂P[|B]) * (P B).toReal
      = ∑ i ∈ s.filter (fun i ↦ P (Bi i) ≠ 0),
          (∫ ω, X ω ∂P[|Bi i]) * (P (Bi i)).toReal :=
  sorry

/-- Exercise 8.4.4 (2). With the same hypotheses as the union-equality identity (`ℬ` measurable with
`P[ℬ] ≠ 0`, `{ℬ i}_{i ∈ s}` finite, measurable, pairwise disjoint with `⋃ i ∈ s, ℬ i = ℬ`, and `X`
integrable), if `E[X | ℬ i] ≤ α` for every `i` in the non-null index set
`I* = s.filter (fun i ↦ P (ℬ i) ≠ 0)`, then `E[X | ℬ] ≤ α`. -/
theorem condExp_le_of_forall_condExp_le_finset (Bi : ι → Set Ω) (s : Finset ι)
    (hmeas : ∀ i ∈ s, MeasurableSet (Bi i)) (hdisj : (s : Set ι).PairwiseDisjoint Bi)
    {B : Set Ω} (hBmeas : MeasurableSet B) (hB0 : P B ≠ 0)
    (hunion : ⋃ i ∈ s, Bi i = B) {X : Ω → ℝ} (hX : Integrable X P) {α : ℝ}
    (hbound : ∀ i ∈ s.filter (fun i ↦ P (Bi i) ≠ 0), (∫ ω, X ω ∂P[|Bi i]) ≤ α) :
    (∫ ω, X ω ∂P[|B]) ≤ α :=
  sorry

end ProbabilityTheory

end
