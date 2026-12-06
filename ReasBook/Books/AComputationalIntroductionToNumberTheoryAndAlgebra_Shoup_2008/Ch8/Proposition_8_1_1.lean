/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Lattice

/-!
# Proposition 8.1.1: De Morgan's law for events

De Morgan's law says that for all events `𝒜` and `ℬ` over a sample space `Ω`,

`(𝒜 ∪ ℬ)ᶜ = 𝒜ᶜ ∩ ℬᶜ` and `(𝒜 ∩ ℬ)ᶜ = 𝒜ᶜ ∪ ℬᶜ`.

An event is a subset of the sample space `Ω`, and complement is `Ω \ 𝒜`, so both identities are
exactly mathlib's `Set.compl_union` and `Set.compl_inter` on `Set Ω` (`Set.compl_def` records that
`𝒜ᶜ` is the source's `Ω \ 𝒜`). This item is therefore pure canonical reuse: the labeled main entry
is the `#check` block below, and no new declaration, owner, or sibling foundation module is
warranted.
-/

universe u

/-
Proposition 8.1.1. For all events `A B : Set Ω`,
`(A ∪ B)ᶜ = Aᶜ ∩ Bᶜ` and `(A ∩ B)ᶜ = Aᶜ ∪ Bᶜ`.
-/
#check (Set.compl_union :
  ∀ {α : Type u} (A B : Set α), (A ∪ B)ᶜ = Aᶜ ∩ Bᶜ)
#check (Set.compl_inter :
  ∀ {α : Type u} (A B : Set α), (A ∩ B)ᶜ = Aᶜ ∪ Bᶜ)
