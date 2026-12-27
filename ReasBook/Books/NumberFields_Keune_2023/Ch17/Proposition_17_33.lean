/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_27
public import NumberFields_Keune_2023.Ch17.Proposition_17_27_Top
public import NumberFields_Keune_2023.Ch17.Notation_17_1
public import NumberFields_Keune_2023.Ch17.Notation_17_23_Quotient
public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_28

@[expose] public section

namespace NumberFieldText.Ch17

universe u
open NumberField.Ramification

theorem lower_ramification_quotient_via_inverse_herbrand
    (F E : Type u) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E]
    [ValuativeRel F] [ValuativeRel E] [ValuativeExtension F E]
    [TopologicalSpace F] [TopologicalSpace E] [LocalField.IsGaloisCharZeroExtension F E]
    (H : Subgroup Gal(E/F)) [H.Normal] [ValuativeRel (IntermediateField.fixedField H)]
    [ValuativeExtension F (IntermediateField.fixedField H)]
    [ValuativeExtension (IntermediateField.fixedField H) E]
    [FiniteDimensional F (IntermediateField.fixedField H)]
    [FiniteDimensional (IntermediateField.fixedField H) E]
    (hdec : (ValuativeRel.valuation E).valuationSubring.decompositionSubgroup F = ⊤)
    (hdec' : (ValuationSubring.decompositionSubgroup F
      (ValuativeRel.valuation (IntermediateField.fixedField H)).valuationSubring) = ⊤)

    (x : ℝ) :
    let E' := IntermediateField.fixedField H
    let ψH := psi (herbrandPhiHomeomorph E' E)
    ramificationGroupAt F E' x =
      Subgroup.map (IsGalois.normalAutEquivQuotient H).toMonoidHom
        (ramificationQuotientAt H (ramificationGroupAt F E) (ψH x)) := by
  letI : (ValuativeRel.valuation (IntermediateField.fixedField H)).HasExtension
      (ValuativeRel.valuation E) := Restriction.extension_of_order
  dsimp only
  rw [ramificationQuotientAt_eq_ramificationGroupAt,psi,herbrandPhiHomeomorph_symm_apply]

end NumberFieldText.Ch17
