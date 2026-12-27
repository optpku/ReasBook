/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Lemma_14_46
public import NumberFields_Keune_2023.Ch14.Proposition_14_44

@[expose] public noncomputable section
universe u
open scoped NumberField nonZeroDivisors IsMulCommutative Pointwise
open IsDedekindDomain
namespace NumberField.NFReciprocity
open Modulus NFChange ArtinAtModulus
set_option backward.isDefEq.respectTransparency false
variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L] [Algebra K L] [FiniteDimensional K L]

open IntermediateField
variable {V : Type u} [Field V] [NumberField V] [Algebra K V]
  [Algebra L V] [IsScalarTower K L V] [FiniteDimensional K V] [IsAbelianGalois K L]

set_option maxHeartbeats 2000000 in
lemma detect (A : IntermediateField K V) [Normal K A]
    (ht : A ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (σ : Gal(V/K)) (ha : AlgEquiv.restrictNormalHom A σ = 1)
    (hl : AlgEquiv.restrictNormalHom L σ = 1) : σ = 1 := by
  have h : σ ∈ A.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact ha
  have h' : σ ∈ (IsScalarTower.toAlgHom K L V).fieldRange.fixingSubgroup := by
    apply (mem_fixingSubgroup_iff _ _).mpr
    rintro _ ⟨x,rfl⟩
    change σ (algebraMap L V x) = algebraMap L V x
    exact (σ.restrictNormal_commutes L x).symm.trans (congrArg (fun τ : Gal(L/K) => algebraMap L V (τ x)) hl)
  have hh : σ ∈ A.fixingSubgroup ⊓ (IsScalarTower.toAlgHom K L V).fieldRange.fixingSubgroup :=
    ⟨h,h'⟩
  rwa [← fixingSubgroup_sup,ht,fixingSubgroup_top,Subgroup.mem_bot] at hh

set_option maxHeartbeats 2000000 in
lemma composite (A : IntermediateField K V) [IsAbelianGalois K A]
    (ht : A ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤) :
    IsAbelianGalois K V := by
  let B := (IsScalarTower.toAlgHom K L V).fieldRange
  letI : IsGalois K B := IsGalois.of_algEquiv (IsScalarTower.toAlgHom K L V).equivFieldRange
  have h : IsGalois K ↥(A ⊔ B) := { }
  have htop : A ⊔ B = ⊤ := ht
  rw [htop] at h
  letI : IsGalois K V := isGalois_iff_isGalois_top.mp h
  refine { is_comm.comm := ?_ }
  intro σ τ
  apply mul_inv_eq_one.mp
  apply detect A ht
  · rw [map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one]; exact mul_comm _ _
  · rw [map_mul,map_inv,map_mul,map_mul,mul_inv_eq_one]; exact mul_comm _ _

set_option maxHeartbeats 2000000 in
lemma combine (A : IntermediateField K V) [IsAbelianGalois K A]
    (ht : A ⊔ (IsScalarTower.toAlgHom K L V).fieldRange = ⊤)
    (hb : A ⊓ (IsScalarTower.toAlgHom K L V).fieldRange = ⊥)
    (σ : Gal(L/K)) (τ : Gal(A/K)) :
    ∃ δ : Gal(V/K), AlgEquiv.restrictNormalHom L δ = σ ∧ AlgEquiv.restrictNormalHom A δ = τ := by
  letI := composite A ht
  let g := IsScalarTower.toAlgHom K L V
  letI : FiniteDimensional K g.fieldRange := g.toLinearMap.finiteDimensional_range
  let f : Gal(V/K) →* Gal(L/K) × Gal(A/K) :=
    (AlgEquiv.restrictNormalHom L).prod (AlgEquiv.restrictNormalHom A)
  have hi : Function.Injective f := by
    rw [← MonoidHom.ker_eq_bot_iff]
    apply eq_bot_iff.mpr
    intro δ h
    have e : f δ = 1 := h
    exact Subgroup.mem_bot.mpr (detect A ht δ (congrArg Prod.snd e) (congrArg Prod.fst e))
  have hc : Nat.card Gal(V/K) = Nat.card (Gal(L/K) × Gal(A/K)) := by
    rw [Nat.card_prod,IsGalois.card_aut_eq_finrank,IsGalois.card_aut_eq_finrank,
      IsGalois.card_aut_eq_finrank,mul_comm,g.equivFieldRange.toLinearEquiv.finrank_eq]
    have he := (LinearDisjoint.of_inf_eq_bot hb).finrank_sup
    rwa [ht,finrank_top'] at he
  obtain ⟨δ,he⟩ := (Nat.bijective_iff_injective_and_card f).mpr ⟨hi,hc⟩ |>.2 (σ,τ)
  exact ⟨δ,congrArg Prod.fst he,congrArg Prod.snd he⟩
end NumberField.NFReciprocity
