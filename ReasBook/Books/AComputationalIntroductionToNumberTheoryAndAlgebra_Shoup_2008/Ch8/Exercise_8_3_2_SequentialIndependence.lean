/-
Authors: Yankun Wang
-/

module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.ConditionalProbability
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable

/-!
# Sequential conditional independence

The source criterion of Exercise 8.3.2 (Exercise 8.13 of the book): a finite family of random
variables is mutually independent exactly when each variable has, conditionally on the event that
all previous variables take prescribed values, the same law as its unconditional marginal.

* `ProbabilityTheory.seqCondEvent` is the concrete event
  `(X_{j₁} = s_{j₁}) ∩ ⋯ ∩ (X_{j_m} = s_{j_m})` indexed by a finite index set `J`;
* `ProbabilityTheory.SeqCondIndep` is the resulting condition on the family, a `Prop` valued
  predicate, since mutual independence itself is the `Prop` `ProbabilityTheory.iIndepFun`.

The side conditions `s j ∈ Set.range (X j)` (the source's `s_j ∈ S_j`, with `S_j` the image of
`X_j`) and positive mass of the conditioning event are explicit, because `μ[· | ·]` vanishes on
zero-mass conditions.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

variable {Ω : Type*} {ι : Type*} {β : ι → Type*} [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (β i)]

/-- `seqCondEvent X J s` is the source's event
`(X_{j₁} = s_{j₁}) ∩ ⋯ ∩ (X_{j_m} = s_{j_m})` for the finite index set `J`: the set of sample
points `ω` on which `X j ω = s j` for every `j ∈ J`. -/
def seqCondEvent (X : ∀ i, Ω → β i) (J : Finset ι) (s : ∀ i, β i) : Set Ω :=
  ⋂ j ∈ J, rvEvent (X j) (s j)

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] in
/-- Defining equation of `seqCondEvent`: the prefix event is the intersection of the events
`X j = s j` over `j ∈ J`. -/
theorem seqCondEvent_def (X : ∀ i, Ω → β i) (J : Finset ι) (s : ∀ i, β i) :
    seqCondEvent X J s = ⋂ j ∈ J, rvEvent (X j) (s j) := rfl

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] in
/-- Membership in `seqCondEvent`: `ω` lies in the prefix event exactly when `X j ω = s j` for
every index `j` in the index set. -/
theorem mem_seqCondEvent_iff (X : ∀ i, Ω → β i) (J : Finset ι) (s : ∀ i, β i) (ω : Ω) :
    ω ∈ seqCondEvent X J s ↔ ∀ j ∈ J, X j ω = s j := by
  simp only [seqCondEvent, Set.mem_iInter, rvEvent, Set.mem_preimage, Set.mem_singleton_iff]

omit [MeasurableSpace Ω] [∀ i, MeasurableSpace (β i)] in
/-- Each chosen value lies in its own prefix event when the prefix contains its index: if `i ∈ J`
then `X i ω = s i` for every `ω ∈ seqCondEvent X J s`. -/
theorem eq_of_mem_seqCondEvent (X : ∀ i, Ω → β i) (J : Finset ι) (s : ∀ i, β i)
    {i : ι} (hi : i ∈ J) {ω : Ω} (hω : ω ∈ seqCondEvent X J s) : X i ω = s i :=
  (mem_seqCondEvent_iff X J s ω).mp hω i hi

/-- The family `X` of random variables is *sequentially conditionally independent* with respect to
`μ` along the prefix map `early` when, for every index `i` other than `i₀` (the source's `i = 1`,
so that `i ≠ i₀` is the source's `i = 2, …, n`) and every assignment `s` of values in the images
of the prefix variables of positive conditioning mass, the variable `X i` conditioned on the
event that the prefix variables take the values `s` has the unconditional law of `X i`:
`μ[X i = s i | (X j = s j)_{j ∈ early i}] = μ (X i = s i)`. -/
def SeqCondIndep (X : ∀ i, Ω → β i) (μ : Measure Ω) (i₀ : ι) (early : ι → Finset ι) : Prop :=
  ∀ i, i ≠ i₀ → ∀ s : ∀ i, β i, (∀ j ∈ early i, s j ∈ Set.range (X j)) →
    0 < μ (seqCondEvent X (early i) s) →
      μ[rvEvent (X i) (s i) | seqCondEvent X (early i) s] =
        μ (rvEvent (X i) (s i))

omit [∀ i, MeasurableSpace (β i)] in
/-- Elimination form of `SeqCondIndep`: apply the sequential conditional criterion at an index
`i ≠ i₀` to an assignment `s` satisfying the image-membership and positive-mass side conditions. -/
theorem SeqCondIndep.elim {X : ∀ i, Ω → β i} {μ : Measure Ω} {i₀ : ι} {early : ι → Finset ι}
    (h : SeqCondIndep X μ i₀ early) {i : ι} (hi : i ≠ i₀) (s : ∀ i, β i)
    (hs : ∀ j ∈ early i, s j ∈ Set.range (X j)) (hpos : 0 < μ (seqCondEvent X (early i) s)) :
    μ[rvEvent (X i) (s i) | seqCondEvent X (early i) s] = μ (rvEvent (X i) (s i)) :=
  h i hi s hs hpos

/-- Unfolding form of `SeqCondIndep`: the sequential conditional independence condition holds
exactly when every variable other than the base index `i₀` has its unconditional law
conditionally on the prescribed values of the prefix variables. -/
theorem seqCondIndep_iff (X : ∀ i, Ω → β i) (μ : Measure Ω) (i₀ : ι)
    (early : ι → Finset ι) :
    SeqCondIndep X μ i₀ early ↔
      ∀ i, i ≠ i₀ → ∀ s : ∀ i, β i, (∀ j ∈ early i, s j ∈ Set.range (X j)) →
        0 < μ (seqCondEvent X (early i) s) →
          μ[rvEvent (X i) (s i) | seqCondEvent X (early i) s] =
            μ (rvEvent (X i) (s i)) := sorry

end ProbabilityTheory
