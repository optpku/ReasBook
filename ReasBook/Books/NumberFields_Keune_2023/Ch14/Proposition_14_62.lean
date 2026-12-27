/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Correspondence
public import NumberFields_Keune_2023.Ch14.Remark_14_31
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Proposition 14.22 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

universe u

variable {K M : Type u} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M]

/-- Inclusion of abelian subextensions of the same field is equivalent to
inclusion of their extension character groups, in the same direction. -/
theorem intermediateField_le_iff_extensionRayCharacters_le (E F : IntermediateField K M) :
    E ≤ F ↔ Modulus.extensionRayCharacters K E ≤ Modulus.extensionRayCharacters K F := by
  obtain ⟨m,h⟩ := NFCharacter.level K M
  rw [NFCharacter.image m h E,NFCharacter.image m h F,
    Subgroup.map_le_map_iff_of_injective (NFCharacter.injective m h)]
  exact (OrderIso.le_iff_le (NFCharacter.correspondence K M)).symm

end NumberField
