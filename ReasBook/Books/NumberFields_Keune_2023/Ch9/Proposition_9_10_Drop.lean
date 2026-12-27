/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_10_Tame

@[expose] public noncomputable section
open scoped NumberField IsMulCommutative
open NumberField IntermediateField NFUnique
set_option backward.isDefEq.respectTransparency false
namespace NFPrimary
variable (L : Type*) [Field L] [NumberField L] [IsAbelianGalois ℚ L]
lemma index_eq (B : IntermediateField ℚ L) : B.fixingSubgroup.index = Module.finrank ℚ B := by
  apply Nat.mul_right_cancel (Nat.card_pos (α := B.fixingSubgroup))
  rw [Subgroup.index_mul_card, IsGalois.card_aut_eq_finrank,
    IsGalois.card_fixingSubgroup_eq_finrank,Module.finrank_mul_finrank]

set_option maxHeartbeats 1800000 in
lemma span_top (F B : IntermediateField ℚ L) (hi : F ⊓ B = ⊥)
    (hc : Nat.card F.fixingSubgroup ∣ Module.finrank ℚ B) :
    F ⊔ B = ⊤ ∧ Nat.card F.fixingSubgroup = Module.finrank ℚ B := by
  let H := F.fixingSubgroup
  let J := B.fixingSubgroup
  have hs : H ⊔ J = ⊤ := by
    have h := IsGalois.intermediateFieldEquivSubgroup.map_inf F B
    have he : (F ⊓ B).fixingSubgroup = H ⊔ J := h
    rwa [hi,fixingSubgroup_bot,eq_comm] at he
  have he : J.relIndex H = Module.finrank ℚ B := by
    rw [← Subgroup.relIndex_sup_right H J,hs,Subgroup.relIndex_top_right,index_eq]
  have h := Subgroup.card_mul_index (J.subgroupOf H)
  change Nat.card (J.subgroupOf H) * J.relIndex H = Nat.card H at h
  rw [he] at h
  have heq : Nat.card H = Module.finrank ℚ B :=
    Nat.dvd_antisymm hc (dvd_of_mul_left_eq _ h)
  have hb : J.subgroupOf H = ⊥ := by
    have h1 : Nat.card (J.subgroupOf H) = 1 := Nat.mul_right_cancel
      (Module.finrank_pos (R := ℚ) (M := B)) (by rw [h, heq,one_mul])
    exact (Subgroup.eq_of_le_of_card_ge bot_le (by simpa using h1.le)).symm
  have hm : (F ⊔ B).fixingSubgroup = ⊥ := by
    rw [fixingSubgroup_sup]
    apply bot_unique
    intro σ hσ
    have ht : (⟨σ,hσ.1⟩ : H) ∈ J.subgroupOf H := hσ.2
    rw [hb, Subgroup.mem_bot] at ht
    exact Subgroup.mem_bot.mpr (congrArg Subtype.val ht)
  refine ⟨?_,heq⟩
  rw [← IsGalois.fixedField_fixingSubgroup (F ⊔ B),hm,fixedField_bot]

set_option maxHeartbeats 1800000 in
lemma drop (q : ℕ) [Fact q.Prime] (B : IntermediateField ℚ L)
    (hb : Module.finrank ℚ B = q - 1) (hu : Away B q) (hn : ¬q ∣ Module.finrank ℚ L) :
    ∃ F : IntermediateField ℚ L, F ⊔ B = ⊤ ∧
      Module.finrank ℚ F * (q-1) = Module.finrank ℚ L ∧
      Algebra.IsUnramifiedIn (𝓞 F) (Ideal.span ({(q:ℤ)} : Set ℤ)) := by
  obtain ⟨P,hp,ho⟩ := prime_over L q
  let F := fixedField (P.inertia Gal(L/ℚ))
  have hF : F.fixingSubgroup = P.inertia Gal(L/ℚ) := fixingSubgroup_fixedField _
  have ht := fixed_unram L q P
  have hi : F ⊓ B = ⊥ := by
    let D := F ⊓ B
    have hd : Module.finrank ℚ D = 1 := by
      by_contra hd
      obtain ⟨t,hpr,hr⟩ := NumberField.exists_not_isUnramifiedIn (K := D) (𝒪 := 𝓞 D) hd
      apply hr
      apply (unr_iff L D t hpr).mpr
      by_cases h : t = q
      · subst t
        exact fun Q hQ => ((unr_iff L F q hpr).mp ht Q hQ).trans
          (fixingSubgroup_le (show D ≤ F from inf_le_left))
      · exact fun Q hQ => ((unr_iff L B t hpr).mp (hu t hpr h) Q hQ).trans
          (fixingSubgroup_le (show D ≤ B from inf_le_right))
    exact IntermediateField.finrank_eq_one_iff.mp hd
  obtain ⟨hs,he⟩ := span_top L F B hi (by rw [hF,hb];exact tame_bound L q hn P)
  rw [IsGalois.card_fixingSubgroup_eq_finrank,hb] at he
  exact ⟨F,hs,by rw [← he,Module.finrank_mul_finrank],ht⟩
end NFPrimary
