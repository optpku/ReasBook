/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_7_Assignment
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4

/-!
# Definition 8.3.8: pairwise and mutual independence of random variables

For a family `X : (i : ι) → Ω → S i` of random variables, pairwise independence is `2`-wise
independence, i.e. `X i` and `X j` are independent for every two distinct indices `i ≠ j`.
Mutual independence is `k`-wise independence for every positive `k`, equivalently the product
factorization (8.13) `μ (⋂ j ∈ J, X j = s.value j) = ∏ j ∈ J, μ (X j = s.value j)` for every
assignment `s` and every finite set `J` of indices.

The canonical owners are reused: mathlib's `ProbabilityTheory.iIndepFun` for mutual independence,
the §8.6 owner `RandomVariable.PairwiseIndependent` for pairwise independence, and the §8.3
predicates `ProbabilityTheory.kWiseIndep` and `ProbabilityTheory.KWiseIndep` for the `k`-wise
layer. The labeled declarations below are the bridges between these owners and the source's
fixed-value events `X j = s.value j` supplied by `Assignment`. The all-positive-`k` form of
mutual independence is the bridge `iIndepFun_iff_forall_pos_KWiseIndep`, and the measure-agnostic
explicit product form (8.13) is `KWiseIndep_iff_forall_assignment_prod`.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

namespace RandomVariable

universe u v w

variable {Ω : Type u} {ι : Type v} {S : Type w}
  [MeasurableSpace Ω] [Fintype Ω] [MeasurableSingletonClass Ω]
  [MeasurableSpace S] [MeasurableSingletonClass S]

/-- Definition 8.3.8 (1): a homogeneous family `X : ι → Ω → S` is pairwise independent exactly
when every assignment `s` to `X` gives a pairwise independent family of fixed-value events
`X i = s.value i`. This is the `k = 2` case of `eventKWiseIndep`, after rewriting the `k`-wise
condition `KWiseIndep` to the assignment quantifier. -/
theorem pairwiseIndependent_iff_eventPairwise {X : ι → Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    RandomVariable.PairwiseIndependent X μ ↔
      ∀ s : Assignment X, eventPairwiseIndep s.event μ := sorry

/-- Definition 8.3.8 (1): pairwise independence of a homogeneous family `X` is exactly `2`-wise
independence in the assignment-quantified sense `ProbabilityTheory.KWiseIndep`, which quantifies
over subfamilies of cardinality at most `2` and hence agrees with `i ≠ j` for every index set. -/
theorem pairwiseIndependent_iff_KWiseIndep_two {X : ι → Ω → S} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    RandomVariable.PairwiseIndependent X μ ↔ KWiseIndep X 2 μ := sorry

end RandomVariable

variable {Ω : Type u} {ι : Type v} [MeasurableSpace Ω] [Fintype Ω]
  [MeasurableSingletonClass Ω]
  {S : ι → Type w} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSingletonClass (S i)]

/-- Definition 8.3.8 (2), the `k`-wise form: mutual independence of a family
`X : ∀ i, Ω → S i` is equivalent to assignment-quantified `k`-wise independence
`ProbabilityTheory.KWiseIndep X k μ` for every positive `k`. No probability hypothesis on `μ`
is imposed, matching the measure-agnostic right-hand side. -/
theorem iIndepFun_iff_forall_pos_KWiseIndep {X : ∀ i, Ω → S i} {μ : Measure Ω} [IsProbabilityMeasure μ]
    [∀ i, MeasurableSingletonClass (S i)] :
    iIndepFun X μ ↔ ∀ k : ℕ, 0 < k → KWiseIndep X k μ := sorry

/-- Definition 8.3.8 (2), equation (8.13), over an arbitrary measure: assignment-based
`k`-wise independence of `X` is equivalent to the explicit product factorization
`μ (⋂ j ∈ J, s.event j) = ∏ j ∈ J, μ (s.event j)` for every assignment `s` and every finite set
`J` of indices with `J.card ≤ k`, where `s.event j` is the event `X j = s.value j`. -/
theorem KWiseIndep_iff_forall_assignment_prod {X : ∀ i, Ω → S i} {k : ℕ} {μ : Measure Ω} [IsProbabilityMeasure μ] :
    KWiseIndep X k μ ↔ ∀ (s : Assignment X) (J : Finset ι), J.card ≤ k →
      μ (⋂ j ∈ J, s.event j) = ∏ j ∈ J, μ (s.event j) := sorry

end ProbabilityTheory
