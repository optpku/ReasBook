/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.NumberField.Cyclotomic.Galois
public import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Tactic
public import Mathlib.NumberTheory.DirichletCharacter.Orthogonality
public import Mathlib.NumberTheory.NumberField.Discriminant.Basic

@[expose] public noncomputable section
namespace NFCDF
open Module IsCyclotomicExtension.Rat Finset
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 1200000 in
lemma card_rule {G : Type*} [CommGroup G] (H J : Subgroup G) :
    Nat.card ↥(H ⊔ J) * Nat.card ↥(H ⊓ J) = Nat.card H * Nat.card J := by
  have h := Subgroup.relIndex_mul_relIndex ⊥ J (H ⊔ J) bot_le le_sup_right
  have e := Subgroup.relIndex_mul_relIndex ⊥ (H ⊓ J) H bot_le inf_le_left
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,Subgroup.relIndex_sup_right] at h
  rw [Subgroup.relIndex_bot_left,Subgroup.relIndex_bot_left,Subgroup.inf_relIndex_left] at e
  rw [← h,← e];ring

variable (n : ℕ) [NeZero n] (L : Type*) [Field L] [NumberField L]
    [IsCyclotomicExtension {n} ℚ L] [IsAbelianGalois ℚ L]

abbrev chars := intermediateFieldEquivSubgroupChar n L ℂ

set_option maxHeartbeats 1200000 in
include n in
lemma rank_rule (K F : IntermediateField ℚ L) :
    finrank F L * finrank ℚ F = finrank ℚ L ∧
    finrank (↥(K ⊔ F)) L * finrank ℚ F = finrank K L * finrank ℚ (↥(K ⊓ F)) := by
  have he := card_rule (chars n L K) (chars n L F)
  rw [← map_sup,← map_inf] at he
  simp only [chars,card_intermediateFieldEquivSubgroupChar] at he
  refine ⟨by rw [mul_comm,finrank_mul_finrank],?_⟩
  apply Nat.eq_of_mul_eq_mul_left (finrank_pos (R := ℚ) (M := K))
  calc
    _ = (finrank ℚ K * finrank ℚ F) * finrank (↥(K ⊔ F)) L := by ring
    _ = _ := by rw [← he,mul_right_comm,finrank_mul_finrank,← mul_assoc,finrank_mul_finrank]

open scoped Classical in
lemma card_fixed (F : IntermediateField ℚ L) :
    (univ.filter (fun σ : Gal(L/ℚ) => σ ∈ F.fixingSubgroup)).card = finrank F L := by
  rw [← IsGalois.card_fixingSubgroup_eq_finrank,Nat.card_eq_fintype_card]
  exact (Fintype.card_subtype (fun σ : Gal(L/ℚ) => σ ∈ F.fixingSubgroup)).symm

set_option maxHeartbeats 1200000 in
open scoped Classical in
lemma card_chars (K F : IntermediateField ℚ L) :
    (univ.filter (fun χ : chars n L K => χ.val ∈ chars n L F)).card =
      finrank ℚ (↥(K ⊓ F)) := by
  rw [← card_intermediateFieldEquivSubgroupChar n L ℂ,map_inf,Nat.card_eq_fintype_card]
  change _ = Fintype.card ↥(chars n L K ⊓ chars n L F)
  rw [← Fintype.card_subtype]
  exact Fintype.card_congr {
    toFun := fun x => ⟨x.val.val,x.val.property,x.property⟩
    invFun := fun x => ⟨⟨x.val,x.property.1⟩,x.property.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }

set_option maxHeartbeats 1200000 in
open scoped Classical in
lemma count (K F : IntermediateField ℚ L) :
    ((univ.filter (fun σ : Gal(L/ℚ) => σ ∉ K.fixingSubgroup)).filter
      (fun σ => σ ∈ F.fixingSubgroup)).card * finrank ℚ F =
    (univ.filter (fun χ : chars n L K => χ.val ∉ chars n L F)).card * finrank K L := by
  have h := card_fixed L (K ⊔ F)
  rw [IntermediateField.fixingSubgroup_sup] at h
  have he : ((univ.filter (fun σ : Gal(L/ℚ) => σ ∉ K.fixingSubgroup)).filter
      (fun σ => σ ∈ F.fixingSubgroup)).card = finrank F L - finrank (↥(K ⊔ F)) L := by
    rw [← card_fixed L F,← h]
    rw [show (univ.filter (fun σ : Gal(L/ℚ) => σ ∉ K.fixingSubgroup)).filter
        (fun σ => σ ∈ F.fixingSubgroup) = (univ.filter (fun σ => σ ∈ F.fixingSubgroup)) \
        (univ.filter (fun σ => σ ∈ K.fixingSubgroup ⊓ F.fixingSubgroup)) by
          ext; simp only [mem_sdiff,mem_filter,mem_univ,true_and,Subgroup.mem_inf];tauto,card_sdiff_of_subset (by intro a; simp only [mem_filter,mem_univ,true_and,Subgroup.mem_inf];tauto)]
  have hh := card_filter_add_card_filter_not (s := univ) (fun χ : chars n L K => χ.val ∈ chars n L F)
  rw [card_chars n L K F,card_univ,← Nat.card_eq_fintype_card] at hh
  have hD : Nat.card (chars n L K) = finrank ℚ K := card_intermediateFieldEquivSubgroupChar n L ℂ K
  rw [hD] at hh
  rw [he,show (univ.filter (fun χ : chars n L K => χ.val ∉ chars n L F)).card =
    finrank ℚ K - finrank ℚ (↥(K ⊓ F)) by omega,Nat.sub_mul,Nat.sub_mul,
    (rank_rule n L K F).1,(rank_rule n L K F).2,finrank_mul_finrank,mul_comm (finrank K L)]
end NFCDF
