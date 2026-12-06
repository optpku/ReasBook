/-
Authors: Yankun Wang
-/

module

public import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Bonferroni partial inclusion-exclusion sums

For a finite family of events `A : ι → Set Ω` and a probability measure `μ`, the source of
Exercise 8.1.4 defines the partial alternating inclusion-exclusion sums

  `α_m = ∑_{k=1}^{m} (-1)^{k-1} ∑_{J ⊆ ι, |J| = k} P[⋂_{j ∈ J} A_j]`

for `m = 0, …, n`, where `n = |ι|`. The reusable data owner `Bonferroni.sum μ A m` is the real
number `α_m`, built from the real-valued measure `μ.real` and Mathlib's canonical finite-subset
index `Finset.powersetCard`. The two source clauses — Boole's inequality and its generalization,
the Bonferroni inequalities — are stated in the labelled source file `Ch8.Exercise_8_1_4`.

The companions below specify the definition (`sum_def`), its boundary values (`sum_zero`,
`sum_one`), and the exact endpoint `α_n = P[⋃ i, A i]` (`sum_card_eq_unionReal`), whose canonical
Mathlib owner is `MeasureTheory.measureReal_biUnion_eq_sum_powerset`.
-/

open MeasureTheory

public section

universe u v

namespace Bonferroni

/-- The partial alternating inclusion-exclusion sum `α_m` of Exercise 8.1.4,
`α_m = ∑_{k=1}^{m} (-1)^{k-1} ∑_{J ⊆ ι, |J| = k} μ.real (⋂_{j ∈ J} A j)`. This is concrete
real-valued data (not a proof obligation): it is the source quantity `α_m`, where `m = 1` gives
Boole's union-bound term `∑ i, μ.real (A i)` and `m = |ι|` gives the exact union probability
`μ.real (⋃ i, A i)`. -/
noncomputable def sum {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) (A : ι → Set Ω) (m : ℕ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 m,
    (-1 : ℝ) ^ (k - 1) * ∑ J ∈ (Finset.univ : Finset ι).powersetCard k, μ.real (⋂ j ∈ J, A j)

/-- Specification of `sum`: it unfolds to the source definition of `α_m`. -/
theorem sum_def {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) (A : ι → Set Ω) (m : ℕ) :
    sum μ A m =
      ∑ k ∈ Finset.Icc 1 m,
        (-1 : ℝ) ^ (k - 1) * ∑ J ∈ (Finset.univ : Finset ι).powersetCard k,
          μ.real (⋂ j ∈ J, A j) := sorry

/-- Base case of the source's indexing: `α_0 = 0`, since the range `k = 1, …, 0` is empty. -/
theorem sum_zero {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) (A : ι → Set Ω) :
    sum μ A 0 = 0 := sorry

/-- The `m = 1` value `α_1 = ∑ i, μ.real (A i)` is Boole's union-bound term (8.6). -/
theorem sum_one {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) (A : ι → Set Ω) :
    sum μ A 1 = ∑ i, μ.real (A i) := sorry

/-- The exact endpoint `α_n = P[⋃ i, A i]` at `n = Fintype.card ι`: the partial sum with `m = |ι|`
recovers the full inclusion-exclusion identity. This is the source's `α_n = α` specialization,
bridged to the canonical Mathlib owner `MeasureTheory.measureReal_biUnion_eq_sum_powerset`. -/
theorem sum_card_eq_unionReal {Ω : Type u} [MeasurableSpace Ω] {ι : Type v} [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {A : ι → Set Ω}
    (hA : ∀ i, MeasurableSet (A i)) :
    sum μ A (Fintype.card ι) = μ.real (⋃ i, A i) := sorry

end Bonferroni
