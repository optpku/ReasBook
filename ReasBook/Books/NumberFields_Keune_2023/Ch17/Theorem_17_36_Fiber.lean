/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Relative

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

lemma image_card {G G' : Type*} [Group G] [Group G'] (f : G →* G') (A : Subgroup G) :
    Nat.card A = Nat.card (A.map f) * Nat.card (A ⊓ f.ker : Subgroup G) := by
  rw [← Subgroup.relIndex_ker,mul_comm,← Subgroup.relIndex_bot_left,
    ← Subgroup.relIndex_bot_left]
  rw [← Subgroup.inf_relIndex_left A f.ker]
  exact (Subgroup.relIndex_mul_relIndex (⊥ : Subgroup G) (A ⊓ f.ker) A
    bot_le inf_le_left).symm

lemma zero_at (A B : Type u) [Field A] [Field B] [Algebra A B] [ValuativeRel B] :
    ramificationGroupAt A B 0 = ramificationFiltration A B 0 := by
  simp [ramificationGroupAt]

set_option maxHeartbeats 1500000 in
lemma phi_zero (A B : Type u) [Field A] [Field B] [Algebra A B] [ValuativeRel B]
    [FiniteDimensional A B] : herbrandPhi A B 0 = 0 :=
  herbrandPhi_of_mem_Icc_neg_one_zero A B _ ⟨by norm_num,le_rfl⟩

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
lemma group_card (x : ℝ) :
    Nat.card (ramificationGroupAt F E x) =
      Nat.card (ramificationGroupAt F (IntermediateField.fixedField H) (herbrandPhi (IntermediateField.fixedField H) E x)) *
        Nat.card (ramificationGroupAt (IntermediateField.fixedField H) E x) := by
  have he : (IsGalois.normalAutEquivQuotient H).toMonoidHom.comp (QuotientGroup.mk' H) =
      res := MonoidHom.ext (fun σ => IsGalois.normalAutEquivQuotient_apply H σ)
  have h := image F E H x
  rw [ramificationQuotientAt,Subgroup.map_map,he] at h
  rw [image_card res,IntermediateField.restrictNormalHom_ker,fixingSubgroup_fixedField,h]
  congr 1
  unfold ramificationGroupAt
  split_ifs with hx
  · simpa only [start F E,start (IntermediateField.fixedField H) E,ramificationSubextension] using
      (show Nat.card (ramificationFiltration F E (-1) ⊓ H : Subgroup Gal(E/F)) =
          Nat.card (ramificationFiltration (IntermediateField.fixedField H) E (-1)) from level_card F E H (-1))
  · exact level_card F E H _

lemma ratio (x : ℝ) :
    ramificationOrderRatio F (IntermediateField.fixedField H) (herbrandPhi (IntermediateField.fixedField H) E x) * ramificationOrderRatio (IntermediateField.fixedField H) E x =
      ramificationOrderRatio F E x := by
  have h0 := group_card F E H 0
  rw [phi_zero,zero_at,zero_at,zero_at] at h0
  unfold ramificationOrderRatio
  rw [group_card F E H x,h0,Nat.cast_mul,Nat.cast_mul,div_mul_div_comm]

end NumberField.Ramification.Restriction
