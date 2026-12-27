/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Order.Preorder.Finite

@[expose] public section

noncomputable section

universe u

namespace NumberField

/-- A subgroup `M ≤ G` is a *maximal cyclic subgroup* of `G` when `M` is cyclic and no strictly
larger cyclic subgroup of `G` contains `M`: for every subgroup `N ≤ G` that is cyclic and contains
`M`, we have `N ≤ M`. -/
def IsMaximalCyclic {G : Type u} [Group G] (M : Subgroup G) : Prop :=
  IsCyclic ↥M ∧ ∀ N : Subgroup G, IsCyclic ↥N → M ≤ N → N ≤ M

/-- Unfolding of `IsMaximalCyclic`: `M` is a maximal cyclic subgroup of `G` exactly when `M` is
cyclic and every cyclic subgroup `N ≤ G` containing `M` is contained in `M`. -/
theorem isMaximalCyclic_iff {G : Type u} [Group G] {M : Subgroup G} :
    IsMaximalCyclic M ↔ IsCyclic ↥M ∧ ∀ N : Subgroup G, IsCyclic ↥N → M ≤ N → N ≤ M := Iff.rfl

/-- The first defining condition of a maximal cyclic subgroup: `M` is cyclic. -/
theorem IsMaximalCyclic.isCyclic {G : Type u} [Group G] {M : Subgroup G}
    (hM : IsMaximalCyclic M) : IsCyclic ↥M := hM.1

/-- The second defining condition of a maximal cyclic subgroup: any cyclic subgroup `N ≤ G`
containing `M` is contained in `M`. -/
theorem IsMaximalCyclic.le_of_le_of_isCyclic {G : Type u} [Group G] {M N : Subgroup G}
    (hM : IsMaximalCyclic M) (hMN : M ≤ N) (hN : IsCyclic ↥N) : N ≤ M := hM.2 N hN hMN

def dSubgroup (G : Type u) [Group G] : Subgroup G := sInf {M : Subgroup G | IsMaximalCyclic M}

/-- Membership in `D(G)`: an element `x ∈ G` lies in `D(G)` exactly when it lies in every maximal
cyclic subgroup of `G`. -/
theorem mem_dSubgroup_iff {G : Type u} [Group G] {x : G} :
    x ∈ dSubgroup G ↔ ∀ M : Subgroup G, IsMaximalCyclic M → x ∈ M := Subgroup.mem_sInf

/-- Universal property of `D(G)`: a subgroup `H ≤ G` is contained in `D(G)` exactly when it is
contained in every maximal cyclic subgroup of `G`. -/
theorem le_dSubgroup_iff {G : Type u} [Group G] {H : Subgroup G} :
    H ≤ dSubgroup G ↔ ∀ M : Subgroup G, IsMaximalCyclic M → H ≤ M := le_sInf_iff

/-- Elimination rule for `D(G)`: every element of `D(G)` lies in every maximal cyclic subgroup of
`G`. -/
theorem dSubgroup_le {G : Type u} [Group G] {M : Subgroup G} (hM : IsMaximalCyclic M) :
    dSubgroup G ≤ M := sInf_le hM

theorem exists_isMaximalCyclic_le {G : Type u} [Group G] [Fintype G] (g : G) :
    ∃ M : Subgroup G, IsMaximalCyclic M ∧ Subgroup.zpowers g ≤ M := by
  classical
  letI : Finite (Subgroup G) :=
    Finite.of_injective (fun H : Subgroup G ↦ (H : Set G)) SetLike.coe_injective
  obtain ⟨M, hle, hmax⟩ := Finite.exists_le_maximal
    (p := fun M : Subgroup G ↦ IsCyclic ↥M) (a := Subgroup.zpowers g) inferInstance
  exact ⟨M, ⟨hmax.prop, fun _ hN hMN ↦ hmax.le_of_ge hN hMN⟩, hle⟩

/-- In a cyclic group the only maximal cyclic subgroup is `⊤`, so `D(G) = ⊤`. -/
theorem dSubgroup_eq_top_of_isCyclic {G : Type u} [Group G] [IsCyclic G] : dSubgroup G = ⊤ := by
  obtain ⟨g, hg⟩ := isCyclic_iff_exists_zpowers_eq_top.mp (inferInstance : IsCyclic G)
  have htop : IsCyclic ↥(⊤ : Subgroup G) :=
    (Subgroup.isCyclic_iff_exists_zpowers_eq_top _).mpr ⟨g, hg⟩
  apply top_unique
  exact le_dSubgroup_iff.mpr (fun _ hM ↦ hM.le_of_le_of_isCyclic le_top htop)

end NumberField
