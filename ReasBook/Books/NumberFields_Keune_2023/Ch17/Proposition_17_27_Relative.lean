/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Sum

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

set_option maxHeartbeats 1500000 in
/-- The subgroup filtration of the intermediate extension is literally
the intersection filtration after forgetting the extra base scalars. -/
lemma relative_card (M : IntermediateField F E) [ValuativeRel M] [TopologicalSpace M]
    [IsNonarchimedeanLocalField M] [(v₀ M).HasExtension (v₀ E)] (i : ℤ) :
    Nat.card (ramificationSubextension M.fixingSubgroup (ramificationFiltration F E) i) =
      Nat.card (ramificationFiltration M E i) := by
  let A := ramificationFiltration M E i
  let B := ramificationSubextension M.fixingSubgroup (ramificationFiltration F E) i
  have he (τ : Gal(E/M)) :
      τ.restrictScalars F ∈ ramificationFiltration F E i ↔ τ ∈ A := by
    unfold A
    rw [mem_iff,mem_iff]
    rfl
  let e : A → B := fun τ =>
    ⟨τ.val.restrictScalars F,(he τ.val).mpr τ.property,τ.val.commutes⟩
  have hi : Function.Injective e :=
    fun _ _ h => Subtype.ext (AlgEquiv.restrictScalars_injective F (congrArg Subtype.val h))
  have hs : Function.Surjective e := by
    intro σ
    let τ := fixingSubgroupEquiv M ⟨σ.val,σ.property.2⟩
    exact ⟨⟨τ,(he τ).mp σ.property.1⟩,Subtype.ext rfl⟩
  exact (Nat.card_congr (Equiv.ofBijective e ⟨hi,hs⟩)).symm

open IntermediateField
variable (H : Subgroup Gal(E/F)) [H.Normal]
variable [ValuativeRel (IntermediateField.fixedField H)] [TopologicalSpace (IntermediateField.fixedField H)] [IsNonarchimedeanLocalField (IntermediateField.fixedField H)]
   [(v₀ F).HasExtension (v₀ (IntermediateField.fixedField H))] [(v₀ (IntermediateField.fixedField H)).HasExtension (v₀ E)]
   [FiniteDimensional (IntermediateField.fixedField H) E]
local notation "res" => AlgEquiv.restrictNormalHom (IntermediateField.fixedField H)

lemma level_card (i : ℤ) :
    Nat.card (ramificationSubextension H (ramificationFiltration F E) i) =
      Nat.card (ramificationFiltration (IntermediateField.fixedField H) E i) := by
  have h := relative_card F E (IntermediateField.fixedField H) i
  rw [fixingSubgroup_fixedField] at h
  exact h

set_option maxHeartbeats 1500000 in
lemma index_cutoff (σ : Gal(E/F)) (hσ : σ ∉ H) :
    let V := ramificationFiltration F E
    let j := (ramificationIndexGH H V σ).toNat
    σ ∈ V ((j:ℤ)-1) ⊔ H ∧ σ ∉ V (j:ℤ) ⊔ H := by
  letI := field_dvr E
  obtain ⟨N,hN⟩ := exists_ramificationFiltration_eq_bot (F:=F) (E:=E)
  let V := ramificationFiltration F E
  have hb : V (-1) ⊔ H = ⊤ := by rw [show V (-1) = ⊤ from start F E,top_sup_eq]
  have hs : σ ∉ V (N:ℤ) ⊔ H := by rw [show V (N:ℤ) = ⊥ from hN N le_rfl,bot_sup_eq]; exact hσ
  obtain ⟨j,hp,hn⟩ := cut (fun i => V i ⊔ H) hb
    (fun _ _ h => sup_le_sup (ramificationFiltration_antitone F E h) le_rfl) σ ⟨N,hs⟩
  dsimp only
  rw [ramificationIndexGH_eq_of_mem_notMem H _ (ramificationFiltration_antitone F E) σ j hp hn,
    ENat.toNat_coe]
  exact ⟨hp,hn⟩

end NumberField.Ramification.Restriction
