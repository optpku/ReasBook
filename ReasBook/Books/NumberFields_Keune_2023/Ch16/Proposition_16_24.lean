/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch16.Proposition_16_24_TotallyRamified

/-! # Proposition 16.19 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u v

namespace LocalField

variable {F : Type u} [Field F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]

theorem normGroup_contains_uniformizer {E : Type v} [Field E] [ValuativeRel E]
    [TopologicalSpace E] [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsAbelianGalois F E]
    [Valuation.HasExtension (ValuativeRel.valuation F)
      (ValuativeRel.valuation E)] :
    ((∃ π : Fˣ, valuation F π = 1 ∧ π ∈ Algebra.normGroup F E) ↔ IsTotallyRamified F E) :=
  normGroup_contains_uniformizer_iff

end LocalField
