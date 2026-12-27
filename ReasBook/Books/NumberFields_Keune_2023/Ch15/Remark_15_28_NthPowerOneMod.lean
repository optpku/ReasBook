/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import NumberFields_Keune_2023.Ch14.Proposition_14_10_ArtinUnitSystem
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

def nthPowerSubgroup (n : ℕ) : Subgroup Kˣ :=
  Subgroup.map (powMonoidHom n) (⊤ : Subgroup Kˣ)

def nthPowerOneMod (n : ℕ) (𝔪 : Modulus K) : Subgroup Kˣ :=
  nthPowerSubgroup n ⊔ 𝔪.oneModSubgroup

abbrev nthPowerOneModQuotient (n : ℕ) (𝔪 : Modulus K) : Type u :=
  Kˣ ⧸ nthPowerOneMod n 𝔪

end Modulus

end NumberField
