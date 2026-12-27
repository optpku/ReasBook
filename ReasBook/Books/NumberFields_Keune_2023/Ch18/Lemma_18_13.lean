/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Lemma_18_64_NormRelation
public import NumberFields_Keune_2023.Ch18.Proposition_18_15_NormBasis

/-! # Lemma 18.3 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {G : Type u} [Group G] [Fintype G]
private theorem cyclicSubgroupSum_coeff_eq_normMap_coeff (x : FreeAbelianGroup (Subgroup G)) (g : G) (H : CyclicSubgroup G)
    (hg : Subgroup.zpowers g = H.1) :
    (FreeAbelianGroup.toFinsupp (cyclicSubgroupSum G x)) H = (normMap G x).coeff g := by
  classical
  induction x using FreeAbelianGroup.induction_on with
  | zero => simp
  | of U =>
    rw [normMap_of, normElement_coeff]
    simp only [cyclicSubgroupSum, FreeAbelianGroup.lift_apply_of, map_sum,
      Finsupp.finsetSum_apply, FreeAbelianGroup.toFinsupp_of]
    have hU : H.1 ≤ U ↔ g ∈ U := hg ▸ Subgroup.zpowers_le
    by_cases hin : g ∈ U
    · rw [if_pos hin, Finset.sum_eq_single H]
      · simp
      · intro J hJ hj
        simp [hj]
      · simp [hU, hin]
    · rw [if_neg hin]
      apply Finset.sum_eq_zero
      intro J hJ
      have hne : J ≠ H := by
        rintro rfl
        exact hin (hU.mp (Finset.mem_filter.mp hJ).2)
      simp [hne]
  | neg U ih => simpa only [map_neg, Finsupp.neg_apply, MonoidAlgebra.coeff_neg] using congrArg Neg.neg ih
  | add x y hx hy => simpa only [map_add, Finsupp.add_apply, MonoidAlgebra.coeff_add] using congrArg₂ (· + ·) hx hy

theorem ker_cyclicSubgroupSum_eq_normRelation (G : Type u) [Group G] [Fintype G] :
    (cyclicSubgroupSum G).ker = normRelation G := by
  classical
  ext x
  change cyclicSubgroupSum G x = 0 ↔ normMap G x = 0
  constructor
  · intro hx
    ext g
    let H : CyclicSubgroup G := ⟨Subgroup.zpowers g, by simpa [cyclicSubgroups] using (Subgroup.zpowers g).isCyclic_iff_exists_zpowers_eq_top.mpr ⟨g,rfl⟩⟩
    simpa [hx] using (cyclicSubgroupSum_coeff_eq_normMap_coeff x g H rfl).symm
  · intro hx
    apply (FreeAbelianGroup.equivFinsupp _).injective
    ext H
    obtain ⟨g,hg⟩ := H.1.isCyclic_iff_exists_zpowers_eq_top.mp (Finset.mem_filter.mp H.2).2
    simpa [hx] using cyclicSubgroupSum_coeff_eq_normMap_coeff x g H hg

/-- Membership in `Ker(π'_G)`: an element of `ℤΣ(G)` lies in the kernel of `cyclicSubgroupSum G`
exactly when `π'_G` annihilates it. -/
theorem mem_ker_cyclicSubgroupSum_iff (G : Type u) [Group G] [Fintype G]
    (x : FreeAbelianGroup (Subgroup G)) :
    x ∈ (cyclicSubgroupSum G).ker ↔ cyclicSubgroupSum G x = 0 := Iff.rfl

/-- Kernel-membership transported to `NR(G)` through the norm map `π_G`: an element of `ℤΣ(G)`
lies in `Ker(π'_G)` exactly when it is annihilated by `normMap G`, i.e. exactly when it is a norm
relation. -/
theorem mem_ker_cyclicSubgroupSum_iff_normMap (G : Type u) [Group G] [Fintype G]
    (x : FreeAbelianGroup (Subgroup G)) :
    x ∈ (cyclicSubgroupSum G).ker ↔ normMap G x = 0 := by
  rw [ker_cyclicSubgroupSum_eq_normRelation, mem_normRelation_iff]

end NumberField
