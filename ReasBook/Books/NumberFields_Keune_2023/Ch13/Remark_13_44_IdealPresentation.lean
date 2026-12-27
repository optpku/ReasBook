/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_53_DirichletCharacter

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

noncomputable def DirichletChar.coprimeIdealHom {𝔪 : Modulus K} (χ : DirichletChar K 𝔪) :
    𝔪.coprimeSubgroup →* ℂˣ :=
  χ.comp (RayClassGroup.mk 𝔪)

noncomputable def DirichletChar.ofIdealHom {𝔪 : Modulus K} (g : 𝔪.coprimeSubgroup →* ℂˣ)
    (hray : 𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup ≤ MonoidHom.ker g) : DirichletChar K 𝔪 :=
  QuotientGroup.lift (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup) g hray

end Modulus

end NumberField
