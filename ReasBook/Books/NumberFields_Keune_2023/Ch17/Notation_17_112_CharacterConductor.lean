/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import NumberFields_Keune_2023.Ch17.Notation_17_112_CharacterField
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField.LocalField

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  [IsAbelianGalois F E] [ValuativeRel F] [ValuativeRel E]

def characterConductor (χ : Gal(E/F) →* ℂˣ) :
    Ideal (ValuativeRel.valuation F).valuationSubring :=
  (ValuativeRel.valuation F).valuationSubring.conductor
    (IntermediateField.fixedByCharacter (F := F) (E := E) χ)

theorem characterConductor_def (χ : Gal(E/F) →* ℂˣ) :
    characterConductor (F := F) (E := E) χ =
      (ValuativeRel.valuation F).valuationSubring.conductor
        (IntermediateField.fixedByCharacter (F := F) (E := E) χ) := rfl

/-- The trivial character has conductor the whole valuation ring, since `F_1 = F` and the norm
group of `F : F` is all of `Fˣ`. -/
theorem characterConductor_one :
    characterConductor (F := F) (E := E) (1 : Gal(E/F) →* ℂˣ) =
      IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring ^ 0 := by
  let K := IntermediateField.fixedByCharacter (F := F) (E := E) (1 : Gal(E/F) →* ℂˣ)
  have hK : K = ⊥ := by
    simp [K, IntermediateField.fixedByCharacter]
  have hr : Module.finrank F K = 1 := by
    rw [hK]
    exact IntermediateField.finrank_bot
  have h : 0 ∈ (ValuativeRel.valuation F).valuationSubring.conductorSet K := by
    intro a _
    refine ⟨Units.map (algebraMap F K) a, Units.ext ?_⟩
    change Algebra.norm F (algebraMap F K (a : F)) = (a : F)
    rw [Algebra.norm_algebraMap,hr,pow_one]
  exact congrArg (IsLocalRing.maximalIdeal (ValuativeRel.valuation F).valuationSubring ^ ·)
    (Nat.eq_zero_of_le_zero (Nat.sInf_le h))

/-- The exponent of `𝔣_χ` is the least level `s` with `U_F ^ (s) ⊆ N_F ^ (F_χ)(F_χ^*)`, the
defining level of the conductor of `F_χ : F`. -/
theorem characterConductorLevel_mem_conductorSet (χ : Gal(E/F) →* ℂˣ)
    (h : ((ValuativeRel.valuation F).valuationSubring.conductorSet
      (IntermediateField.fixedByCharacter (F := F) (E := E) χ)).Nonempty) :
    (ValuativeRel.valuation F).valuationSubring.conductorLevel
        (IntermediateField.fixedByCharacter (F := F) (E := E) χ) ∈
      (ValuativeRel.valuation F).valuationSubring.conductorSet
        (IntermediateField.fixedByCharacter (F := F) (E := E) χ) := Nat.sInf_mem h

/-- Every level whose higher unit group lies in the norm group of `F_χ` bounds the exponent of the
character conductor `𝔣_χ`. -/
theorem characterConductorLevel_le_of_mem_conductorSet (χ : Gal(E/F) →* ℂˣ) {s : ℕ}
    (hs : s ∈ (ValuativeRel.valuation F).valuationSubring.conductorSet
      (IntermediateField.fixedByCharacter (F := F) (E := E) χ)) :
    (ValuativeRel.valuation F).valuationSubring.conductorLevel
        (IntermediateField.fixedByCharacter (F := F) (E := E) χ) ≤ s := Nat.sInf_le hs

end NumberField.LocalField
