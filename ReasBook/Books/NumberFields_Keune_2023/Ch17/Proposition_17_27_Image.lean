/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Formula

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

open IntermediateField
variable (H : Subgroup Gal(E/F)) [H.Normal]
variable [ValuativeRel (IntermediateField.fixedField H)] [TopologicalSpace (IntermediateField.fixedField H)] [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
   [(v₀ F).HasExtension (v₀ (IntermediateField.fixedField H))] [(v₀ (IntermediateField.fixedField H)).HasExtension (v₀ E)]
   [FiniteDimensional (IntermediateField.fixedField H) E]
local notation "res" => AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma lift_mem (σ : Gal(E/F)) (x : ℝ) :
    σ ∈ (ramificationGroupAt F E x ⊔ H) ↔
      res σ ∈ ramificationGroupAt F (IntermediateField.fixedField H) (herbrandPhi (IntermediateField.fixedField H) E x) := by
  by_cases hm : σ ∈ H
  · have he : res σ = 1 := by
      apply MonoidHom.mem_ker.mp
      rwa [IntermediateField.restrictNormalHom_ker,IntermediateField.fixingSubgroup_fixedField]
    rw [he]
    exact iff_of_true (le_sup_right (a:=ramificationGroupAt F E x) hm) (Subgroup.one_mem _)
  let V := ramificationFiltration F E
  let j := (ramificationIndexGH H V σ).toNat
  obtain ⟨ha,hb⟩ := index_cutoff F E H σ hm
  have he : σ ∈ ramificationGroupAt F E x ⊔ H ↔ x ≤ (j:ℝ)-1 := by
    have h := real_cut (fun i => V i ⊔ H)
      (fun _ _ h => sup_le_sup (ramificationFiltration_antitone F E h) le_rfl) σ j ha hb x
    unfold ramificationGroupAt
    split_ifs with hx
    · rw [if_pos hx] at h
      rwa [top_sup_eq]
    · rwa [if_neg hx] at h
  obtain ⟨hp,hn⟩ := index_cut F (IntermediateField.fixedField H) _ (restrict_ne F E H σ hm)
  have hi := real_cut _ (ramificationFiltration_antitone F (IntermediateField.fixedField H)) (res σ) _ hp hn
    (herbrandPhi (IntermediateField.fixedField H) E x)
  rw [phi_of_restriction F E H σ hm,add_sub_cancel_right,(herbrandPhi_strictMono (IntermediateField.fixedField H) E).le_iff_le]
    at hi
  exact he.trans hi.symm

set_option maxHeartbeats 1500000 in
/-- Membership after restriction is membership in the product with the kernel.
The identification is through the canonical Galois restriction map. -/
lemma image (x : ℝ) :
    Subgroup.map (IsGalois.normalAutEquivQuotient H).toMonoidHom
      (ramificationQuotientAt H (ramificationGroupAt F E) x) =
        ramificationGroupAt F (IntermediateField.fixedField H) (herbrandPhi (IntermediateField.fixedField H) E x) := by
  have he : (IsGalois.normalAutEquivQuotient H).toMonoidHom.comp (QuotientGroup.mk' H) =
      res := MonoidHom.ext (fun σ => IsGalois.normalAutEquivQuotient_apply H σ)
  rw [ramificationQuotientAt,Subgroup.map_map,he]
  apply Subgroup.ext
  intro σ'
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective (F:=F) (K₁:=(IntermediateField.fixedField H)) (E:=E) σ'
  rw [← Subgroup.mem_comap,Subgroup.comap_map_eq,IntermediateField.restrictNormalHom_ker,
    IntermediateField.fixingSubgroup_fixedField]
  exact lift_mem F E H σ x

end NumberField.Ramification.Restriction
