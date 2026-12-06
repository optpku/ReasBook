/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Basic

/-!
# Definition 8.1.4: union, intersection, and complement of events

An event is a subset of the sample space `Ω`; there is no probability-specific owner beyond
`Set Ω`. All three operations are the usual `Set` operations `A ∪ B`, `A ∩ B`, and `Aᶜ`, whose
logical readings are "the event `A` or the event `B` occurs (or both)", "both `A` and `B` occur",
and "`A` does not occur". The source writes the complement as `Ω \ A`; this is the same set as
`Aᶜ`, recorded below by `Event.compl_eq_univ_sdiff`.
-/

@[expose] public section

namespace ProbabilityTheory

/-- Definition 8.1.4: an event of the sample space `Ω` is a subset of `Ω`. This is a transparent
type synonym for `Set Ω`, so the `Set` operations union, intersection, and complement apply
directly. -/
abbrev Event (Ω : Type u) : Type u := Set Ω

/-- Definition 8.1.4 (1): the union `A ∪ B` of events is the event that `A` or `B` (or both)
occurs. -/
theorem Event.mem_union_iff {Ω : Type u} (A B : Event Ω) (x : Ω) :
    x ∈ A ∪ B ↔ x ∈ A ∨ x ∈ B := sorry

/-- Definition 8.1.4 (2): the intersection `A ∩ B` of events is the event that both `A` and `B`
occur. -/
theorem Event.mem_inter_iff {Ω : Type u} (A B : Event Ω) (x : Ω) :
    x ∈ A ∩ B ↔ x ∈ A ∧ x ∈ B := sorry

/-- Definition 8.1.4 (3): the complement `Aᶜ` of an event is the event that `A` does not
occur. -/
theorem Event.mem_compl_iff {Ω : Type u} (A : Event Ω) (x : Ω) :
    x ∈ Aᶜ ↔ x ∉ A := sorry

/-- Definition 8.1.4 (4): the source's complement `Ω \ A` of an event `A` coincides with the set
complement `Aᶜ`. -/
theorem Event.compl_eq_univ_sdiff {Ω : Type u} (A : Event Ω) :
    Aᶜ = Set.univ \ A := sorry

/-- Definition 8.1.4 (5): every event is a subset of the sample space `Ω`. -/
theorem Event.subset_univ {Ω : Type u} (A : Event Ω) : A ⊆ Set.univ := sorry

end ProbabilityTheory

/-
Reuse block for Definition 8.1.4: the canonical pointwise membership API of the set operations
used in the statements above.
-/
#check @Set.mem_union
#check @Set.mem_inter_iff
#check @Set.mem_compl_iff
#check @Set.subset_univ
