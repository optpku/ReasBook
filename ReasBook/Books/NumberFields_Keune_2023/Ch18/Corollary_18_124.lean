/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_124_ArtinLFunction
public import NumberFields_Keune_2023.Ch18.Corollary_18_124_InducedCharacter

/-! # Corollary 18.62 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

variable {K L : Type u} [Field K] [Field L] [Algebra K L] [NumberField K] [NumberField L]
  [FiniteDimensional K L] [IsGalois K L]

theorem artinL_regularCharacter (A : ArtinLFunction K L) (s : ℂ) :
    A.toFun ⊤ s (Representation.topCharacter (Representation.regularCharacter (Gal(L/K)))) =
      dedekindZeta L s := by
  rw [← Representation.inducedCharacter_bot_trivial]
  exact A.induction_property_bot s

end NumberField
