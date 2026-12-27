/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Sum
public import NumberFields_Keune_2023.Ch17.Notation_17_1
public import Mathlib.Data.ENat.BigOperators

@[expose] public noncomputable section
universe u
open scoped BigOperators
open IsLocalRing NumberFieldText.Ch17
namespace NumberField.Ramification.Restriction
set_option backward.isDefEq.respectTransparency false
local notation "v₀" => ValuativeRel.valuation
local notation "O[" K "]" => Valuation.valuationSubring (v₀ K)
local notation "P[" K "]" => maximalIdeal O[K]

open scoped ENat
lemma extension_of_order {A B : Type u} [Field A] [Field B] [Algebra A B]
    [ValuativeRel A] [ValuativeRel B] [ValuativeExtension A B] :
    (v₀ A).HasExtension (v₀ B) := by
  exact ⟨ValuativeRel.isEquiv _ _⟩

open scoped Classical in
lemma top_one {G : Type*} [Group G] (V : ℤ → Subgroup G) :
    ramificationIndexTop V 1 = ⊤ := by
  simp [ramificationIndexTop]

variable (F E : Type u) [Field F] [Field E] [Algebra F E]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
    [(v₀ F).HasExtension (v₀ E)]
    [FiniteDimensional F E] [IsGalois F E]

set_option maxHeartbeats 1500000 in
lemma top_of_ne (σ : Gal(E/F)) (h : σ ≠ 1) :
    ramificationIndexTop (ramificationFiltration F E) σ =
      (ramificationIndex (ramificationFiltration F E) σ : ℕ∞) := by
  obtain ⟨ha,hb⟩ := index_cut F E σ h
  exact index_top_cast _ (ramificationFiltration_antitone F E) σ _ ha hb

open IntermediateField
variable (H : Subgroup Gal(E/F)) [H.Normal]
variable [ValuativeRel (IntermediateField.fixedField H)] [TopologicalSpace (IntermediateField.fixedField H)] [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
   [(v₀ F).HasExtension (v₀ (IntermediateField.fixedField H))] [(v₀ (IntermediateField.fixedField H)).HasExtension (v₀ E)]
   [FiniteDimensional (IntermediateField.fixedField H) E]
local notation "res" => AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)

set_option maxHeartbeats 1500000 in
open scoped Classical in
lemma top_sum [Fintype H] (σ : Gal(E/F)) :
    ramificationIndexTop (ramificationFiltration F (IntermediateField.fixedField H)) (res σ) *
      (Nat.card (ramificationFiltration (IntermediateField.fixedField H) E 0) : ℕ∞) =
      ∑ t : H, ramificationIndexTop (ramificationFiltration F E) (σ * t) := by
  by_cases h : σ ∈ H
  · have he : res σ = 1 := by
      apply MonoidHom.mem_ker.mp
      rwa [IntermediateField.restrictNormalHom_ker,IntermediateField.fixingSubgroup_fixedField]
    have hn : (Nat.card (ramificationFiltration (IntermediateField.fixedField H) E 0) : ℕ∞) ≠ 0 :=
      by exact_mod_cast (Nat.card_pos (α:=ramificationFiltration (IntermediateField.fixedField H) E 0)).ne'
    rw [he,top_one,ENat.top_mul hn,eq_comm]
    apply ENat.sum_eq_top.mpr
    refine ⟨⟨σ⁻¹,H.inv_mem h⟩,Finset.mem_univ _,?_⟩
    change ramificationIndexTop _ (σ * σ⁻¹) = ⊤
    rw [mul_inv_cancel,top_one]
  · rw [top_of_ne F (IntermediateField.fixedField H) _ (restrict_ne F E H σ h),← Nat.cast_mul,index_sum F E H σ h,
      Nat.cast_sum]
    exact Finset.sum_congr rfl fun t _ =>
      (top_of_ne F E _ (translate_outside F E H σ h t)).symm

end NumberField.Ramification.Restriction
