/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch9.Proposition_9_8_Signs

@[expose] public noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace NFComplex
open NumberField IntermediateField
variable (L : Type*) [Field L] [NumberField L]
set_option maxHeartbeats 1600000 in
lemma index_two [IsGalois ℚ L] (F : IntermediateField ℚ L) (hf : Nat.card F.fixingSubgroup = 2) :
    ∃ σ : Gal(L/ℚ), σ ≠ 1 ∧ σ^2 = 1 ∧ ∀ x : L, x ∈ F ↔ σ x = x := by
  obtain ⟨σ,hne,hu⟩ := (Nat.card_eq_two_iff' 1).mp hf
  refine ⟨σ,fun h => hne (Subtype.ext h),?_,fun x => ?_⟩
  · have h : σ^2 = 1 := by rw [← hf]; exact pow_card_eq_one'
    exact congrArg Subtype.val h
  · have hx : x ∈ F ↔ x ∈ fixedField F.fixingSubgroup := by rw [IsGalois.fixedField_fixingSubgroup]
    rw [hx,mem_fixedField_iff]
    refine ⟨fun h => h σ σ.2,fun h τ ht => ?_⟩
    by_cases he : (⟨τ,ht⟩ : F.fixingSubgroup) = 1
    · have hh : τ = 1 := congrArg Subtype.val he
      rw [hh]; rfl
    · have hh : τ = σ.val := congrArg Subtype.val (hu _ he)
      rwa [hh]

variable (r : ℕ) [IsCyclotomicExtension {2^(r+2)} ℚ L]
lemma z_inj (z : L) (hz : IsPrimitiveRoot z (2 ^ (r + 2))) :
    Function.Injective (fun σ : Gal(L/ℚ) => σ z) := by
  intro σ τ he
  apply AlgEquiv.coe_toAlgHom_injective
  apply (hz.powerBasis ℚ).algHom_ext
  simpa only [IsPrimitiveRoot.powerBasis_gen,AlgEquiv.coe_toAlgHom] using he

set_option maxHeartbeats 1600000 in
lemma sine_deg (hr : 0 < r) (z : L) (hz : IsPrimitiveRoot z (2 ^ (r + 2))) :
    Module.finrank ℚ (IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L)) = 2^r := by
  let F := IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L)
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {2^(r+2)} ℚ L
  have h0 := hz.ne_zero (by positivity)
  obtain ⟨σ,hσ⟩ := sine_aut L r z hz
  have hm : σ ∈ F.fixingSubgroup := by
    have h : σ.toAlgHom.comp F.val = F.val := by
      apply IntermediateField.adjoin_algHom_ext ℚ
      intro x hx
      obtain rfl := Set.mem_singleton_iff.mp hx
      change σ (z-z⁻¹) = z-z⁻¹
      rw [map_sub,map_inv₀,hσ,inv_neg,inv_inv]; ring
    exact (mem_fixingSubgroup_iff F σ).mpr (fun x hx => DFunLike.congr_fun h ⟨x,hx⟩)
  have hc : Nat.card F.fixingSubgroup = 2 := by
    apply (Nat.card_eq_two_iff' 1).mpr
    refine ⟨⟨σ,hm⟩,?_,?_⟩
    · intro hx
      have h1 : σ = 1 := congrArg Subtype.val hx
      have he : z = -z⁻¹ := by simpa only [h1,AlgEquiv.one_apply] using hσ
      have hz2 : z^2 = -1 := by
        rw [pow_two]
        simpa [mul_neg, mul_inv_cancel₀ h0] using congrArg (z * ·) he
      have hd := (hz.pow_eq_one_iff_dvd 4).mp (by rw [show (4:ℕ) = 2*2 by rfl, pow_mul,hz2];norm_num)
      exact (not_le.mpr (show 4 < 2^(r+2) by
        simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 2 < r+2 by omega))) (Nat.le_of_dvd (by decide) hd)
    · rintro ⟨τ,ht⟩ hn
      have hf := (mem_fixingSubgroup_iff F τ).mp ht (z-z⁻¹)
        (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))
      have hh : (τ z-z)*(τ z+z⁻¹) = 0 := by
        rw [map_sub,map_inv₀] at hf
        have he := congrArg (fun x : L => x * τ z) hf
        simp only [sub_mul,inv_mul_cancel₀ ((map_ne_zero τ).mpr h0)] at he
        linear_combination he - (mul_inv_cancel₀ h0)
      rcases mul_eq_zero.mp hh with h|h
      · exact (hn (Subtype.ext (z_inj L r z hz (show τ z = z from sub_eq_zero.mp h)))).elim
      · exact Subtype.ext (z_inj L r z hz ((eq_neg_of_add_eq_zero_left h).trans hσ.symm))
  rw [IsGalois.card_fixingSubgroup_eq_finrank] at hc
  have he := Module.finrank_mul_finrank ℚ F L
  rw [hc,cyclo_deg (r+1) L,pow_succ] at he
  exact Nat.mul_right_cancel (by decide : 0 < 2) he
open IsCMField
set_option maxHeartbeats 1600000 in
lemma classify (hr : 0 < r) (A : IntermediateField ℚ L) [IsTotallyComplex A]
    (ha : Module.finrank ℚ A = 2 ^ r) (z : L) (hz : IsPrimitiveRoot z (2 ^ (r + 2))) :
    Nonempty (A ≃ₐ[ℚ] CyclotomicField (2^(r+1)) ℚ) ∨
    A = IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L) := by
  letI : IsAbelianGalois ℚ L := IsCyclotomicExtension.isAbelianGalois {2^(r+2)} ℚ L
  have hcard : Nat.card A.fixingSubgroup = 2 := by
    rw [IsGalois.card_fixingSubgroup_eq_finrank]
    have h := Module.finrank_mul_finrank ℚ A L
    rw [ha,cyclo_deg (r+1) L,pow_succ] at h
    exact Nat.mul_left_cancel (by positivity) h
  obtain ⟨σ,hn,hs,hf⟩ := index_two L A hcard
  have hs' : σ (σ z) = z := by
    change (σ * σ) z = z
    rw [← pow_two,hs]; rfl
  rcases signs L r z hz σ hs' with e|e|e|e
  · exact (hn (z_inj L r z hz e)).elim
  · left
    let B := IntermediateField.adjoin ℚ ({z^2} : Set L)
    have hz2 : IsPrimitiveRoot (z^2) (2^(r+1)) := by
      have h := hz.pow_of_dvd (p := 2) (by decide) (dvd_pow_self _ (by omega))
      rwa [pow_succ 2 (r+1),Nat.mul_div_cancel _ (by decide : 0 < 2)] at h
    letI : IsCyclotomicExtension {2^(r+1)} ℚ B :=
      (IntermediateField.isCyclotomicExtension_singleton_iff_eq_adjoin (2^(r+1)) ℚ L B hz2).mpr rfl
    have hb : B ≤ A := by
      apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff]
      apply (hf _).mpr
      rw [map_pow,e,neg_sq]
    have he := IntermediateField.eq_of_le_of_finrank_le hb (le_of_eq (ha.trans (cyclo_deg r B).symm))
    exact ⟨(IntermediateField.equivOfEq he.symm).trans (IsCyclotomicExtension.algEquiv {2^(r+1)} ℚ B _)⟩
  · exfalso
    letI : IsCMField L := IsCyclotomicExtension.Rat.isCMField L (S := {2^(r+2)})
      ⟨_,Set.mem_singleton _,by simpa using Nat.pow_lt_pow_right (by decide : 1 < 2) (show 1 < r+2 by omega)⟩
    have he : σ = (complexConj L).restrictScalars ℚ := by
      apply z_inj L r z hz
      change σ z = complexConj L z
      rw [e]
      let φ : L →+* ℂ := Classical.choice inferInstance
      apply φ.injective
      rw [complexEmbedding_complexConj,map_inv₀]
      exact Complex.inv_eq_conj (Complex.norm_eq_one_of_pow_eq_one
        (show (φ z)^(2^(r+2)) = 1 by rw [←map_pow,hz.pow_eq_one,map_one]) (by positivity))
    have ht : IsTotallyReal A.toSubfield := by
      apply isTotallyReal_iff_le_maximalRealSubfield.mpr
      intro y hy
      apply (complexConj_eq_self_iff L y).mp
      have hh := (hf y).mp hy
      rw [he] at hh
      exact hh
    let φ : A →+* ℂ := Classical.choice inferInstance
    exact IsTotallyComplex.complexEmbedding_not_isReal φ
      (IsTotallyReal.complexEmbedding_isReal (K := A.toSubfield) φ)
  · right
    have hle : IntermediateField.adjoin ℚ ({z-z⁻¹} : Set L) ≤ A := by
      apply IntermediateField.adjoin_le_iff.mpr
      rw [Set.singleton_subset_iff]
      apply (hf _).mpr
      rw [map_sub,map_inv₀,e,inv_neg,inv_inv];ring
    exact (IntermediateField.eq_of_le_of_finrank_le hle
      (le_of_eq (ha.trans (sine_deg L r hr z hz).symm))).symm
end NFComplex
