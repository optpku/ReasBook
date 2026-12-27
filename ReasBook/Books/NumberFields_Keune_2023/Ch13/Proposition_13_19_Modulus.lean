/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_19_Signs
public import NumberFields_Keune_2023.Ch13.Proposition_13_19_ResidueReduction

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

/-- The product homomorphism
`K_𝔪^*/K_𝔪^1 →* (O_K/𝔪₀)^* × ∏_{𝔭 ∣ 𝔪_∞, 𝔭 real} μ₂` induced by residue reduction modulo
`𝔪₀` and the signs at the real places in `𝔪_∞`. -/
def residueClassGroupHomToFiniteResidueUnitsProdRealSigns (𝔪 : Modulus K) :
    𝔪.residueClassGroup →* (𝔪.finiteResidueUnits × 𝔪.realSignGroup) :=
  MonoidHom.prod (residueClassGroupToFiniteResidueUnits 𝔪) (residueClassGroupSignMap 𝔪)

/-- Value rule for the product homomorphism on the class of a unit `α` prime to `𝔪`: its residue
modulo `𝔪₀` together with its signs at the real places in `𝔪_∞`. -/
theorem residueClassGroupHomToFiniteResidueUnitsProdRealSigns_mk (𝔪 : Modulus K)
    (α : 𝔪.primeToSubgroup) :
    residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪 (residueClassGroup.mk 𝔪 α) =
      (primeToResidueUnits 𝔪 α,
        fun w ↦ unitSignAt K (α : Kˣ) (realPlacesInclusion 𝔪 w)) := rfl

end Modulus

end NumberField
