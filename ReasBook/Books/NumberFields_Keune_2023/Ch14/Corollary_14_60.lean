/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Correspondence
public import NumberFields_Keune_2023.Ch14.Remark_14_31
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Corollary 14.20 · Keune, *Number Fields* -/

@[expose] public section

namespace NumberField

universe u

variable {K M : Type u} [Field K] [Field M] [NumberField K] [NumberField M]
  [Algebra K M] [FiniteDimensional K M] [IsAbelianGalois K M]

/-- Intersection and compositum correspond to intersection and product
of the associated subgroups of the global Dirichlet character group. -/
theorem extensionRayCharacters_inf_sup (E F : IntermediateField K M) :
    Modulus.extensionRayCharacters K (↥(E ⊓ F)) = Modulus.extensionRayCharacters K E ⊓ Modulus.extensionRayCharacters K F ∧
    Modulus.extensionRayCharacters K (↥(E ⊔ F)) = Modulus.extensionRayCharacters K E ⊔ Modulus.extensionRayCharacters K F := by
  obtain ⟨m,h⟩ := NFCharacter.level K M
  rw [NFCharacter.image m h (E ⊓ F),NFCharacter.image m h E,NFCharacter.image m h F,
    NFCharacter.image m h (E ⊔ F),OrderIso.map_inf,OrderIso.map_sup,
    Subgroup.map_inf _ _ _ (NFCharacter.injective m h),Subgroup.map_sup]
  exact ⟨rfl,rfl⟩

end NumberField
