/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_3_1_RandomVariable
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_2_4_EventWiseIndependence
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Remark_8_3_2_Independence

/-!
# Assignments to a family of random variables and assignment-based `k`-wise independence

The reusable owners behind Definition 8.3.7 of the book. For a finite family
`X : (i : ι) → Ω → S i` of random variables, an *assignment* is a choice of values `s i` with
`s i` in the image of `X i`; the associated family of events is `i ↦ {ω | X i ω = s i}`. The
family is `k`-wise independent when, for every assignment `s`, the family of events
`X i = s i` is `k`-wise independent.

* `ProbabilityTheory.Assignment` bundles the chosen values together with the image condition;
* `ProbabilityTheory.Assignment.event` maps it to the event family, built from `rvEvent`;
* `ProbabilityTheory.KWiseIndep` is the source's assignment-quantified independence property,
  delegating to the event-level predicate `eventKWiseIndep` of §8.2.

Bridges relate this owner to the pre-existing `kWiseIndep` owner of §8.3 and to mathlib's
`iIndepFun`. These are primitive across §8.3, so they live in this directly importable module;
the labeled source-facing entry in `Ch8/Definition_8_3_7.lean` is a thin consumer.
-/

open MeasureTheory ProbabilityTheory

@[expose] public section

namespace ProbabilityTheory

universe u v w

/-- Definition 8.3.7 (1), assignment data: for a family of random variables
`X : (i : ι) → Ω → S i`, an assignment is a family of values `value i : S i` such that
`value i` lies in the image of `X i` for each `i`. The chosen values are explicit data;
`mem_range` is the source's "`s i` is in the image of `X i`". -/
structure Assignment {Ω : Type u} {ι : Type v} {S : ι → Type w} (X : ∀ i, Ω → S i) where
  /-- The chosen value `s i` at each index. -/
  value : ∀ i, S i
  /-- The source condition that `s i` is in the image of `X i`. -/
  mem_range : ∀ i, value i ∈ Set.range (X i)

namespace Assignment

variable {Ω : Type u} {ι : Type v} {S : ι → Type w} {X : ∀ i, Ω → S i}

/-- Smart constructor for assignments from explicit values and their image-membership proofs. -/
def ofValue (s : ∀ i, S i) (hs : ∀ i, s i ∈ Set.range (X i)) : Assignment X where
  value := s
  mem_range := hs

/-- `ofValue` returns the values it was given. -/
@[simp]
theorem ofValue_value (s : ∀ i, S i) (hs : ∀ i, s i ∈ Set.range (X i)) :
    (ofValue s hs).value = s := sorry

/-- Named construction of an assignment from nonempty images: if each `Set.range (X i)` is
nonempty, choose the corresponding value. Users should rely on the specification lemmas
`Assignment.ofMem_value_mem` and `Assignment.ofMem_spec` rather than inspect the chosen
witnesses. -/
noncomputable def ofMem (hX : ∀ i, (Set.range (X i)).Nonempty) : Assignment X where
  value i := (hX i).some
  mem_range i := (hX i).some_mem

/-- Specification of `Assignment.ofMem`: the value chosen at each index lies in the image of
`X i`. -/
theorem ofMem_value_mem (hX : ∀ i, (Set.range (X i)).Nonempty) (i : ι) :
    (ofMem hX).value i ∈ Set.range (X i) := sorry

/-- Specification form of `Assignment.ofMem`: some family of sample points `ω` realizes the
chosen values, i.e. `X i (ω i) = (ofMem hX).value i` at every index `i`. -/
theorem ofMem_spec (hX : ∀ i, (Set.range (X i)).Nonempty) :
    ∃ ω : ∀ i, Ω, ∀ i, X i (ω i) = (ofMem hX).value i := sorry

/-- The event family `X i = s i` associated with an assignment `s`: at each index `i`, the
source's event that the random variable `X i` takes the assigned value `s i`. -/
def event (s : Assignment X) : ι → Set Ω := fun i ↦ rvEvent (X i) (s.value i)

/-- Defining equation of `Assignment.event`: the event at `i` is `{ω | X i ω = s i}`. -/
theorem event_apply (s : Assignment X) (i : ι) :
    s.event i = rvEvent (X i) (s.value i) := sorry

end Assignment

/-- Membership in an assignment's event family: `ω` satisfies `X i = s i` exactly when
`X i ω = s.value i`. -/
theorem mem_Assignment_event_iff {Ω : Type u} {ι : Type v} {S : ι → Type w}
    {X : ∀ i, Ω → S i} (s : Assignment X) (i : ι) (ω : Ω) :
    ω ∈ s.event i ↔ X i ω = s.value i := sorry

/-- Definition 8.3.7: the family `X` of random variables is `k`-wise independent with respect
to `μ` when, for every assignment `s : Assignment X`, the family of events `X i = s i` is
`k`-wise independent in the sense of `eventKWiseIndep`. -/
def KWiseIndep {Ω : Type u} {ι : Type v} {S : ι → Type w} [MeasurableSpace Ω]
    (X : ∀ i, Ω → S i) (k : ℕ) (μ : Measure Ω) : Prop :=
  ∀ s : Assignment X, eventKWiseIndep s.event k μ

namespace KWiseIndep

variable {Ω : Type u} {ι : Type v} {S : ι → Type w} [MeasurableSpace Ω]
  {X : ∀ i, Ω → S i} {k k' : ℕ} {μ : Measure Ω}

/-- Specification form of `KWiseIndep`: it unfolds to the quantifier over all assignments. -/
theorem iff_forall_assignment :
    KWiseIndep X k μ ↔ ∀ s : Assignment X, eventKWiseIndep s.event k μ :=
  Iff.rfl

/-- Constructor of `KWiseIndep` from the assignment-level independence condition. -/
theorem of_forall_assignment (h : ∀ s : Assignment X, eventKWiseIndep s.event k μ) :
    KWiseIndep X k μ := h

/-- Event-level form at a chosen assignment: `KWiseIndep X k μ` gives `k`-wise independence of
the event family `X i = s i`. -/
theorem event_family (h : KWiseIndep X k μ) (s : Assignment X) :
    eventKWiseIndep s.event k μ := h s

/-- Compatibility form of assignment-based `k`-wise independence: when every `Finset` subfamily
of indices with `J.card ≤ k` extends to one with `J'.card = k`, `KWiseIndep X k' μ` with `k ≤ k'`
implies `KWiseIndep X k μ`. The extension hypothesis is needed because `eventKWiseIndep` quantifies
over subfamilies of cardinality at most `k`, while the project predicate `kWiseIndep` uses
exactly `k`. -/
theorem mono (h_ext : ∀ J : Finset ι, J.card ≤ k → ∃ J' : Finset ι, J ⊆ J' ∧ J'.card = k)
    (h : KWiseIndep X k' μ) (hk : k ≤ k') : KWiseIndep X k μ := sorry

/-- Strong form of `KWiseIndep.mono`: for `0 < k` no extension hypothesis is needed, and
`KWiseIndep X k' μ` with `k ≤ k'` implies `KWiseIndep X k μ`. -/
theorem mono_of_pos (h : KWiseIndep X k' μ) (hk : k ≤ k') (hk0 : 0 < k) :
    KWiseIndep X k μ := sorry

/-- Monotonicity, stated through the universal assignment quantifier, without unfolding
`KWiseIndep`. -/
theorem mono_of_forall_assignment
    (h : ∀ s : Assignment X, eventKWiseIndep s.event k' μ) (hk : k ≤ k') :
    ∀ s : Assignment X, eventKWiseIndep s.event k μ :=
  fun s ↦ eventKWiseIndep_mono (h s) hk

end KWiseIndep

namespace Assignment

variable {Ω : Type u} {ι : Type v} {β : ι → Type w} [MeasurableSpace Ω]
  [∀ i, MeasurableSpace (β i)] {X : ∀ i, Ω → β i} {k : ℕ} {μ : Measure Ω}

/-- The assignment event at `i` is the preimage of the singleton `{s i}` under `X i`, so the
source's event family is the family of singleton preimages of the random variables. -/
theorem event_eq_preimage_singleton (s : Assignment X) (i : ι) :
    s.event i = X i ⁻¹' {s.value i} := sorry

/-- Each assignment event lies in the measurable sets when the random variables are measurable
and singletons are measurable. -/
theorem measurableSet_event [∀ i, MeasurableSingletonClass (β i)]
    (hX : ∀ i, Measurable (X i)) (s : Assignment X) (i : ι) : MeasurableSet (s.event i) := sorry

/-- One-directional bridge from function-level `kWiseIndep` to assignment-based `KWiseIndep`:
for a finite index set, if every `k`-element subfamily of `X` is mutually independent, then for
every assignment `s` the event family `X i = s i` is `k`-wise independent. The extension
hypothesis `h_ext` is required because `kWiseIndep` quantifies over subfamilies of cardinality
exactly `k`, while the event-level condition `eventKWiseIndep` uses cardinality at most `k`.
No converse is asserted. -/
theorem of_kWiseIndep [Finite ι] [IsProbabilityMeasure μ]
    (hX : ∀ i, Measurable (X i)) [∀ i, MeasurableSingletonClass (β i)]
    (h_ext : ∀ J : Finset ι, J.card ≤ k → ∃ J' : Finset ι, J ⊆ J' ∧ J'.card = k)
    (h : kWiseIndep X k μ) : KWiseIndep X k μ := sorry

/-- Mutual independence from assignment-based `k`-wise independence at the maximal index
count: for a nonempty index type and positive `k = Nat.card ι`, assignment-based `k`-wise
independence of `X` yields mutual independence of the full family, i.e. `iIndepFun X μ`. -/
theorem iIndepFun [Finite ι] [IsProbabilityMeasure μ] {k : ℕ} (hk0 : 0 < k)
    (h : KWiseIndep X k μ) (hX : ∀ i, Measurable (X i)) [∀ i, MeasurableSingletonClass (β i)]
    (hk : k = Nat.card ι) (hne : Nonempty ι) : iIndepFun X μ := sorry

end Assignment

end ProbabilityTheory
