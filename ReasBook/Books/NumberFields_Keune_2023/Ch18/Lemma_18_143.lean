/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_143_DSubgroup
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

universe u

namespace NumberField

theorem dSubgroup_le_center {G : Type u} [Group G] [Fintype G] :
    dSubgroup G ≤ Subgroup.center G := by
  intro h hh
  rw [Subgroup.mem_center_iff]
  intro g
  obtain ⟨M, hM, hgM⟩ := exists_isMaximalCyclic_le g
  letI : IsCyclic M := hM.isCyclic
  have hhM : h ∈ M := dSubgroup_le hM hh
  have hg : g ∈ M := hgM (Subgroup.mem_zpowers g)
  exact congrArg Subtype.val (mul_comm' (⟨g, hg⟩ : M) (⟨h, hhM⟩ : M))

end NumberField
