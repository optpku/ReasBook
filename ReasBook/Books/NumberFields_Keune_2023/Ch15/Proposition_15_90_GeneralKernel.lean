/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_90_Maximal

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCommutator
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open Modulus NFChange NFDescent NFExist NFReciprocity NFTransport _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L]
set_option maxHeartbeats 1800000 in
lemma trivial_general (χ : globalRayCharacters K) (m : Modulus K) (ψ : DirichletChar K m)
    (hψ : rayCharacterPullback m ψ = χ.val) :
    χ ∈ DirichletCharKernel K L ↔
      ∀ I : (m.induce L).coprimeSubgroup, ψ (RayClassGroup.mk m (m.normHom L I)) = 1 := by
  change conorm K L χ = 1 ↔ _
  rw [← Subtype.val_inj,conorm_at_modulus (L := L) χ m ψ hψ]
  change rayCharacterPullback _ _ = 1 ↔ _
  rw [← map_one (rayCharacterPullback (m.induce L)),(rayCharacterPullback_injective _).eq_iff]
  constructor
  · intro he I
    exact (conorm_valueAt m ψ I).symm.trans (DFunLike.congr_fun he (RayClassGroup.mk _ I))
  · intro h
    apply MonoidHom.ext
    intro z
    obtain ⟨a,rfl⟩ := QuotientGroup.mk_surjective z
    exact (conorm_valueAt m ψ a).trans (h a)

variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [FiniteDimensional K V]
set_option maxHeartbeats 1800000 in
lemma kernel_mono (f : V →ₐ[K] L) :
    DirichletCharKernel K V ≤ DirichletCharKernel K L := by
  letI : Algebra V L := f.toRingHom.toAlgebra
  letI : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  intro χ h
  change conorm K V χ = 1 at h
  change conorm K L χ = 1
  rw [conorm_tower K V L,h,map_one]

variable [IsAbelianGalois K V]
variable {N : Type u} [Field N] [NumberField N] [Algebra K N] [Algebra L N]
  [Algebra V N] [IsScalarTower K L N] [IsScalarTower K V N]
  [FiniteDimensional L N] [IsAbelianGalois L N]

set_option maxHeartbeats 1800000 in
open scoped Classical in
/-- Restrict an Artin automorphism of the compositum and test it on all characters. -/
lemma restrict_eq_one (h : DirichletCharKernel K V ≤ DirichletCharKernel K L)
    (σ : Gal(N/L)) : AlgEquiv.restrictNormalHom V (σ.restrictScalars K) = 1 := by
  obtain ⟨m,_,hm⟩ := ram_level K V
  obtain ⟨w,hw⟩ := lift_artin (F := L) (M := N) m hm.1.1
  obtain ⟨c,hc⟩ := ramified_level L N
  let d := c ⊔ (w ⊔ m.induce L)
  obtain ⟨I,hI⟩ := full_surj d (enlarge le_sup_left hc) σ
  have hwI : I.val ∈ w.coprimeSubgroup :=
    coprimeSubgroup_le ((le_iff_dvd _ _).mp (show w ≤ d from le_sup_left.trans le_sup_right))
      I.property
  have hmI : I.val ∈ (m.induce L).coprimeSubgroup :=
    coprimeSubgroup_le ((le_iff_dvd _ _).mp
      (show m.induce L ≤ d from le_sup_right.trans le_sup_right)) I.property
  by_contra hσ
  obtain ⟨ξ,hξ⟩ := CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity Gal(V/K) ℂ hσ
  let γ := (m.dualArtin V (full K V) hm.1 ξ).val
  let χ := NFTransport.dual m hm ξ
  have he := (trivial_general χ.val m γ rfl).mp (h χ.property) ⟨I.val,hmI⟩
  apply hξ
  rw [← hI, ← (hw I.val hwI).2]
  exact he

end NumberField.NFCommutator
