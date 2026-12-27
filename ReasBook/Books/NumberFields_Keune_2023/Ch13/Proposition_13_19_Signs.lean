/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_18
public import NumberFields_Keune_2023.Ch13.Example_13_30_UnitSign
public import NumberFields_Keune_2023.Ch13.Definition_13_84_ModulusNorm
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

/-- The inclusion `{w // w ∈ 𝔪.realPlaces} → RealPlace K` of the real places in the infinite
part of `𝔪` into all real infinite places of `K`. -/
def realPlacesInclusion (𝔪 : Modulus K) :
    {w : InfinitePlace K // w ∈ 𝔪.realPlaces} → RealPlace K :=
  fun w ↦ ⟨w.1, w.2.2⟩

/-- Restriction of a family of signs at all real infinite places to the real places contained in
the infinite part of `𝔪`. -/
def restrictToRealPlaces (𝔪 : Modulus K) :
    (RealPlace K → Multiplicative (ZMod 2)) →* 𝔪.realSignGroup :=
  MonoidHom.pi fun w : {w : InfinitePlace K // w ∈ 𝔪.realPlaces} ↦
    (Pi.evalMonoidHom (fun _ : RealPlace K ↦ Multiplicative (ZMod 2)) (realPlacesInclusion 𝔪 w))

def primeToRealSignMap (𝔪 : Modulus K) : 𝔪.primeToSubgroup →* 𝔪.realSignGroup :=
  (restrictToRealPlaces 𝔪).comp ((unitSign K).comp 𝔪.primeToSubgroup.subtype)

/-- Value rule for the sign map on `K_𝔪^*`: a unit prime to `𝔪` is sent to its signs
`sgn(σ_𝔭(α))` at the real places in `𝔪_∞`. -/
theorem primeToRealSignMap_apply (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup)
    (w : {w : InfinitePlace K // w ∈ 𝔪.realPlaces}) :
    primeToRealSignMap 𝔪 α w = unitSignAt K (α : Kˣ) (realPlacesInclusion 𝔪 w) := rfl

/-- The sign map on `K_𝔪^*` is trivial on `K_𝔪^1`, so it descends to the quotient
`K_𝔪^*/K_𝔪^1`. -/
theorem primeToRealSignMap_vanishes_on_oneMod (𝔪 : Modulus K) :
    𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup ≤ MonoidHom.ker (primeToRealSignMap 𝔪) := by
  intro α hα
  funext w
  exact (unitSignAt_eq_one_iff K α.1 (realPlacesInclusion 𝔪 w)).2
    (hα.2 w.1 w.2.1 w.2.2)

def residueClassGroupSignMap (𝔪 : Modulus K) : 𝔪.residueClassGroup →* 𝔪.realSignGroup :=
  QuotientGroup.lift (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup) (primeToRealSignMap 𝔪)
    (primeToRealSignMap_vanishes_on_oneMod 𝔪)

/-- Representative rule for the induced sign map: the class of a unit `α` prime to `𝔪` is sent to
`α ↦ sgn(σ_𝔭(α))` at the real places in `𝔪_∞`. -/
theorem residueClassGroupSignMap_mk (𝔪 : Modulus K) (α : 𝔪.primeToSubgroup)
    (w : {w : InfinitePlace K // w ∈ 𝔪.realPlaces}) :
    residueClassGroupSignMap 𝔪 (residueClassGroup.mk 𝔪 α) w =
      unitSignAt K (α : Kˣ) (realPlacesInclusion 𝔪 w) := rfl

end Modulus

end NumberField
