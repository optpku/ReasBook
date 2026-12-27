/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Set.Lattice

@[expose] public section

universe u v

open Classical in

structure IsExceptionalCollection {ι : Type v} [Fintype ι] {G : Type u} [Group G] [Fintype G]
    (Gs : ι → Subgroup G) : Prop where

  cover : (Set.univ : Set G) = ⋃ i, (Gs i : Set G)

  isExceptional_inf : ∀ J : Finset ι, J.Nonempty → NumberField.Exceptional ((J.inf Gs : Subgroup G))

end

/- The subfamily intersection `G_J = ⨅_{j ∈ J} G_j` of clause (b) is mathlib's `Finset.inf`
on the complete lattice of subgroups, and the convention `G_∅ = G` is its value `⊤` at the
empty subfamily; clause (a) is read elementwise through `Set.iUnion_eq_univ_iff`. -/

/- The reading of clause (b) is the exceptionality predicate owned by
`Ch18.Proposition_18_133_Exceptional`. -/
