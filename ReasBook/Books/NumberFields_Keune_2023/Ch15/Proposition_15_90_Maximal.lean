/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Theorem_15_40
public import NumberFields_Keune_2023.Ch15.Theorem_15_39_Trivial
public import Mathlib.GroupTheory.Abelianization.Defs

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain Filter Topology Module
namespace NumberField.NFCommutator
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]

open scoped commutatorElement
open Modulus NFChange NFDescent NFExist NFReciprocity NFTransport _root_.IntermediateField ArtinAtModulus
variable [FiniteDimensional K L]

set_option maxHeartbeats 1800000 in
lemma abelian [IsGalois K L] : IsAbelianGalois K (fixedField (commutator Gal(L/K))) := by
  let E := fixedField (commutator Gal(L/K))
  refine { is_comm.comm := ?_ }
  intro σ τ
  obtain ⟨x,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L σ
  obtain ⟨y,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  have h : ⁅x,y⁆ ∈ (AlgEquiv.restrictNormalHom E : Gal(L/K) →* Gal(E/K)).ker := by
    rw [E.restrictNormalHom_ker,fixingSubgroup_fixedField]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  rw [MonoidHom.mem_ker,map_commutatorElement,commutatorElement_eq_one_iff_mul_comm] at h
  exact h

variable {V : Type u} [Field V] [NumberField V] [Algebra K V] [IsAbelianGalois K V]

set_option maxHeartbeats 1800000 in
lemma max_abelian (f : V →ₐ[K] L) :
    Nonempty (V →ₐ[K] fixedField (commutator Gal(L/K))) := by
  letI : Algebra V L := f.toRingHom.toAlgebra
  letI : IsScalarTower K V L := IsScalarTower.of_algebraMap_eq' f.comp_algebraMap.symm
  have hd := Abelianization.commutator_subset_ker
    (AlgEquiv.restrictNormalHom V : Gal(L/K) →* Gal(V/K))
  refine ⟨f.codRestrict (fixedField (commutator Gal(L/K))).toSubalgebra ?_⟩
  intro x
  change f x ∈ fixedField (commutator Gal(L/K))
  rw [mem_fixedField_iff]
  intro σ h
  exact (σ.restrictNormal_commutes V x).symm.trans
    (congrArg (fun τ : Gal(V/K) => algebraMap V L (τ x)) (MonoidHom.mem_ker.mp (hd h)))

end NumberField.NFCommutator
