/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Image
public import NumberFields_Keune_2023.Ch17.Proposition_17_24_RealIndex
public import NumberFields_Keune_2023.Ch17.Notation_17_23_Quotient
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_1
public import Mathlib.RingTheory.Valuation.Extension

/-! # Proposition 17.6 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

theorem ramificationQuotientAt_eq_ramificationGroupAt
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    (E : Type u) [Field E] [TopologicalSpace E]
    [ValuativeRel E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal]
    [ValuativeRel (IntermediateField.fixedField H)]
    [(ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension (ValuativeRel.valuation E)]
    [FiniteDimensional (IntermediateField.fixedField H) E]
    (x : ℝ) :
    Subgroup.map (IsGalois.normalAutEquivQuotient H).toMonoidHom
        (ramificationQuotientAt H (ramificationGroupAt F E) x) =
      ramificationGroupAt F (IntermediateField.fixedField H)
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
  exact Restriction.image F E H x

end Ramification

end NumberField
