/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.NumberTheory.MulChar.Basic
public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Data.Complex.Basic
public import Mathlib.Algebra.Group.Units.Equiv
public import Mathlib.Algebra.Group.Equiv.Basic
public import NumberFields_Keune_2023.Ch9.Definition_9_18

@[expose] public section

universe u

namespace CharacterGroup

abbrev characterGroup (G : Type u) [CommGroup G] : Type u := G →* ℂˣ

noncomputable def mulCharEquiv (G : Type u) [CommGroup G] :
    MulChar G ℂ ≃* characterGroup G :=
  MulChar.mulEquivToUnitHom.trans (MulEquiv.monoidHomCongrLeft (toUnits (G := G)).symm)

theorem mulCharEquiv_apply {G : Type u} [CommGroup G] (χ : MulChar G ℂ) :
    mulCharEquiv G χ = MulChar.toUnitHom χ ∘ toUnits (G := G) := rfl

theorem mulCharEquiv_one (G : Type u) [CommGroup G] :
    mulCharEquiv G (1 : MulChar G ℂ) = 1 :=
  map_one (mulCharEquiv G)

end CharacterGroup
