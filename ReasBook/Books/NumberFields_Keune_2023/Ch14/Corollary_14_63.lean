/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch14.Corollary_14_60_Correspondence
public import NumberFields_Keune_2023.Ch14.Remark_14_31
public import Mathlib.FieldTheory.Galois.Abelian

/-! # Corollary 14.23 · Keune, *Number Fields* -/

@[expose] public section

universe u

namespace NumberField.IntermediateField

variable {K L : Type u} [Field K] [Field L] [NumberField K] [NumberField L]
  [Algebra K L] [FiniteDimensional K L] [IsAbelianGalois K L]

/-- The inclusion-preserving bijection takes an intermediate field `E` to
its relative character group inside the relative character group of `L`. -/
theorem subextensionCorrespondence :
    ∃ e : IntermediateField K L ≃o Subgroup (Modulus.extensionRayCharacters K L),
      ∀ E, (e E).map (Modulus.extensionRayCharacters K L).subtype =
        Modulus.extensionRayCharacters K E := by
    obtain ⟨m,h⟩ := NFCharacter.level K L
    let g := (MonoidHom.ofInjective (NFCharacter.injective m h)).trans
      (MulEquiv.subgroupCongr (NFCharacter.range_eq m h).symm)
    refine ⟨(NFCharacter.correspondence K L).trans g.mapSubgroup,fun E => ?_⟩
    rw [NFCharacter.image m h E]
    change ((NFCharacter.correspondence K L E).map g.toMonoidHom).map _ = _
    rw [Subgroup.map_map]
    rfl

end NumberField.IntermediateField
