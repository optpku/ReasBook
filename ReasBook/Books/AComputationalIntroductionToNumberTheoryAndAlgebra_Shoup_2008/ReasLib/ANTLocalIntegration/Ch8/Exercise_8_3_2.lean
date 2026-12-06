/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Exercise_8_3_2_SequentialIndependence

/-!
# Exercise 8.3.2: mutual independence via sequential conditioning

A finite family `{X_i}_{i = 1}^{n}` of random variables is mutually independent if and only if,
for every `i = 2, …, n` and every choice of values `s_j ∈ S_j` (the image of `X_j`),
`P[X_i = s_i | (X_1 = s_1) ∩ ⋯ ∩ (X_{i - 1} = s_{i - 1})] = P[X_i = s_i]`.

Mutual independence is mathlib's `ProbabilityTheory.iIndepFun`, the sequential criterion is
`ProbabilityTheory.SeqCondIndep` of `Ch8/Exercise_8_3_2_SequentialIndependence.lean`, and the
prefix event `(X_1 = s_1) ∩ ⋯ ∩ (X_{i - 1} = s_{i - 1})` is `ProbabilityTheory.seqCondEvent`
applied to the prefix `{j | j < i}` of each index `i`. The source's first index `1` is `0` in
`Fin n`, so `i = 1, …, n` of the source are the indices `i : Fin n`, and the source's
`s_j ∈ S_j` is `s j ∈ Set.range (X j)` for the image sets `S_j`.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω]
  {S : Fin n → Type*} [∀ i, MeasurableSpace (S i)]
  [∀ i, MeasurableSingletonClass (S i)] [∀ i, Finite (S i)]

/-- Exercise 8.3.2 (1): forward direction. If the family `X : ∀ i : Fin n, Ω → S i` is mutually
independent (`ProbabilityTheory.iIndepFun`), then for every `i ≠ 0` and every assignment `s` with
`s j ∈ Set.range (X j)` for `j < i` and positive conditioning mass,
`μ[X i = s i | (X j = s j)_{j < i}] = μ (X i = s i)`. This is the source's `i = 2, …, n`. -/
theorem iIndepFun_imp_SeqCondIndep (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ i, Ω → S i) (hmX : ∀ i, Measurable (X i)) (hn : 1 < n) [NeZero n] :
    iIndepFun X μ →
      SeqCondIndep X μ 0 (fun i ↦ (Finset.univ : Finset (Fin n)).filter (· < i)) := sorry

/-- Exercise 8.3.2 (2): converse direction. If for every `i ≠ 0` and every assignment `s` with
`s j ∈ Set.range (X j)` for `j < i` and positive conditioning mass the conditional probability
`μ[X i = s i | (X j = s j)_{j < i}]` equals the unconditional probability `μ (X i = s i)`, then
`X : ∀ i : Fin n, Ω → S i` is mutually independent (`ProbabilityTheory.iIndepFun`). -/
theorem SeqCondIndep_imp_iIndepFun (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ i, Ω → S i) (hmX : ∀ i, Measurable (X i)) (hn : 1 < n) [NeZero n] :
    SeqCondIndep X μ 0 (fun i ↦ (Finset.univ : Finset (Fin n)).filter (· < i)) →
      iIndepFun X μ := sorry

/-- Exercise 8.3.2: the finite family `X : ∀ i : Fin n, Ω → S i` of random variables is mutually
independent (`ProbabilityTheory.iIndepFun`) if and only if for each `i = 2, …, n` — that is, each
`i ≠ 0` — and for all `s j ∈ S j = Set.range (X j)` with `j < i`, and with the prefix event
`(X j = s j)_{j < i} = seqCondEvent X {j | j < i} s` of positive mass,
`μ[X i = s i | (X j = s j)_{j < i}] = μ (X i = s i)`.

The source's indices `i = 1, …, n` are the indices of `Fin n`, so `i = 1` is `0` and the prefix
`{1, …, i - 1}` is `{j | j < i}`. The hypothesis `1 < n` (the source's `n ≥ 2`) excludes the
vacuous single-variable case not covered by the source's `i = 2, …, n` clause. -/
theorem mutualIndependence_iff_seqCondIndep (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ∀ i, Ω → S i) (hmX : ∀ i, Measurable (X i)) (hn : 1 < n) [NeZero n] :
    iIndepFun X μ ↔
      SeqCondIndep X μ 0 (fun i ↦ (Finset.univ : Finset (Fin n)).filter (· < i)) := sorry

end ProbabilityTheory

#check @ProbabilityTheory.iIndepFun
#check @ProbabilityTheory.seqCondEvent
#check @ProbabilityTheory.SeqCondIndep
#check @ProbabilityTheory.seqCondIndep_iff
