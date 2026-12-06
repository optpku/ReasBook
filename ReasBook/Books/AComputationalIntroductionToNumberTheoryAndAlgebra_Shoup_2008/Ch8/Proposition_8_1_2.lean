/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Set.Lattice

/-!
# Proposition 8.1.2: the Boolean distributive law for events

The Boolean distributive law holds for all events `A`, `B`, and `C`:

`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)` and `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.

An event is a subset of the sample space `Ω`, so both identities are exactly the
distributivity laws of `∩` and `∪` on `Set Ω`, which mathlib owns verbatim. This item is
therefore pure canonical reuse: the labeled main entry is the `#check` block below, and no new
declaration, owner, or sibling foundation module is warranted.
-/

universe u

/-
Proposition 8.1.2. For all events `A B C : Set Ω`,
`A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)` and `A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C)`.
-/
#check (Set.inter_union_distrib_left :
  ∀ {α : Type u} (A B C : Set α), A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C))
#check (Set.union_inter_distrib_left :
  ∀ {α : Type u} (A B C : Set α), A ∪ (B ∩ C) = (A ∪ B) ∩ (A ∪ C))
