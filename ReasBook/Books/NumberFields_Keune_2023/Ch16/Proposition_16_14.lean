/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_14_Reverse
public import NumberFields_Keune_2023.Ch16.Notation_16_21
public import Mathlib.FieldTheory.Galois.Abelian
public import Mathlib.NumberTheory.LocalField.Basic

/-! # Proposition 16.10 · Keune, *Number Fields* -/

@[expose] public section

namespace LocalField

theorem intermediateField_le_iff_normGroup_ge
    (F Ω : Type*) [Field F] [CharZero F] [Field Ω] [Algebra F Ω]
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (E₁ E₂ : IntermediateField F Ω)
    [FiniteDimensional F E₁] [FiniteDimensional F E₂]
    [IsAbelianGalois F E₁] [IsAbelianGalois F E₂] :
    E₁ ≤ E₂ ↔ Algebra.normGroup F E₂ ≤ Algebra.normGroup F E₁ := by
  exact ⟨NFNormOrder.norm_antitone E₁ E₂, NFNormOrder.reverse E₁ E₂⟩

end LocalField
