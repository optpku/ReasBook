/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Theorem_17_36_Chain
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import NumberFields_Keune_2023.Ch17.Notation_17_1
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

theorem psi_comp_of_phi_comp (φH φG' φG : ℝ ≃ₜ ℝ)
    (h : ∀ x : ℝ, φG x = φG' (φH x)) (x : ℝ) :
    psi φG x = psi φH (psi φG' x) := by
  unfold psi
  apply φG.injective
  rw [φG.apply_symm_apply,h,φH.apply_symm_apply,φG'.apply_symm_apply]

theorem herbrandPhi_compFixedField
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type u) [Field E] [TopologicalSpace E] [ValuativeRel E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal]
    [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension
      (ValuativeRel.valuation E)]
    (hdec : (fun U : ValuationSubring (IntermediateField.fixedField H) ↦
        U.decompositionSubgroup F)
      (ValuativeRel.valuation (IntermediateField.fixedField H)).valuationSubring = ⊤)
    [FiniteDimensional F (IntermediateField.fixedField H)]
    [FiniteDimensional (IntermediateField.fixedField H) E] (x : ℝ) :
    herbrandPhi F E x =
      herbrandPhi F (IntermediateField.fixedField H)
        (herbrandPhi (IntermediateField.fixedField H) E x) := by
  letI := _root_.LocalField.IsGaloisCharZeroExtension.isLocalField_base (F:=F) (E:=E)
  letI := _root_.LocalField.IsGaloisCharZeroExtension.isLocalField_total (F:=F) (E:=E)
  obtain ⟨t,ht⟩ := Restriction.intermediate_local F E (IntermediateField.fixedField H)
  letI := t
  letI := ht
  letI : (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation E) :=
    _root_.LocalField.NFArtin.automatic
  letI : (ValuativeRel.valuation F).HasExtension
    (ValuativeRel.valuation (IntermediateField.fixedField H)) :=
    _root_.LocalField.NFArtin.automatic
  exact Restriction.composition F E H x

theorem psi_comp_herbrandPhi
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type u) [Field E] [TopologicalSpace E] [ValuativeRel E] [Algebra F E]
    [FiniteDimensional F E] [IsGalois F E]
    [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal]
    [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension
      (ValuativeRel.valuation E)]
    (hdec : (fun U : ValuationSubring (IntermediateField.fixedField H) ↦
        U.decompositionSubgroup F)
      (ValuativeRel.valuation (IntermediateField.fixedField H)).valuationSubring = ⊤)
    [FiniteDimensional F (IntermediateField.fixedField H)]
    [FiniteDimensional (IntermediateField.fixedField H) E] (x : ℝ) :
    psi (herbrandPhiHomeomorph F E) x =
      psi (herbrandPhiHomeomorph (IntermediateField.fixedField H) E)
        (psi (herbrandPhiHomeomorph F (IntermediateField.fixedField H)) x) := by
  apply psi_comp_of_phi_comp
  exact herbrandPhi_compFixedField F E H hdec

end Ramification

end NumberField
