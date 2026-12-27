/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_19_Signs
public import NumberFields_Keune_2023.Ch13.Proposition_13_19_Modulus

/-! # Proposition 13.6 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

theorem residueClassGroupEquivFiniteResidueUnitsProdRealSigns (𝔪 : Modulus K) :
    ∃ e : 𝔪.residueClassGroup ≃* (𝔪.finiteResidueUnits × 𝔪.realSignGroup),
      e.toMonoidHom = residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪 := by
  let f := residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪
  refine ⟨MulEquiv.ofBijective f ⟨?_, ?_⟩, rfl⟩
  · apply (MonoidHom.ker_eq_bot_iff f).mp
    apply bot_unique
    intro x hx
    obtain ⟨α,rfl⟩ := QuotientGroup.mk'_surjective
      (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup) x
    change f (residueClassGroup.mk 𝔪 α) = 1 at hx
    rw [show f = residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪 from rfl,
      residueClassGroupHomToFiniteResidueUnitsProdRealSigns_mk] at hx
    have hf : primeToResidueUnits 𝔪 α = 1 := congrArg Prod.fst hx
    have hs : 𝔪.unitSignAtModulus α.1 = 1 := congrArg Prod.snd hx
    rw [Subgroup.mem_bot]
    apply (QuotientGroup.eq_one_iff _).mpr
    change α.1 ∈ 𝔪.oneModSubgroup
    rw [oneModSubgroup_inf_oneModSubgroupFinitePart]
    exact ⟨(primeToResidueUnits_eq_one_iff 𝔪 α).mp hf, hs⟩
  · rintro ⟨u,z⟩
    obtain ⟨α,hα⟩ := primeToResidueUnits_surjective 𝔪 u
    obtain ⟨β,hβ⟩ := oneModSubgroupSign_surjective 𝔪 ((𝔪.unitSignAtModulus α.1)⁻¹ * z)
    let β' : 𝔪.primeToSubgroup := ⟨β.1, 𝔪.oneModSubgroupFinitePart_le_primeToSubgroup β.2⟩
    have hf : primeToResidueUnits 𝔪 β' = 1 :=
      (primeToResidueUnits_eq_one_iff 𝔪 β').mpr β.2
    refine ⟨residueClassGroup.mk 𝔪 (α * β'), ?_⟩
    rw [show f = residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪 from rfl,
      residueClassGroupHomToFiniteResidueUnitsProdRealSigns_mk]
    apply Prod.ext
    · change primeToResidueUnits 𝔪 (α * β') = u
      rw [map_mul, hα, hf, mul_one]
    · change 𝔪.unitSignAtModulus (α.1 * β'.1) = z
      rw [map_mul, show 𝔪.unitSignAtModulus β'.1 = _ from hβ, mul_inv_cancel_left]

theorem residueClassGroupEquivFiniteResidueUnitsProdRealSigns_apply (𝔪 : Modulus K)
    (e : 𝔪.residueClassGroup ≃* (𝔪.finiteResidueUnits × 𝔪.realSignGroup))
    (he : e.toMonoidHom = residueClassGroupHomToFiniteResidueUnitsProdRealSigns 𝔪)
    (α : 𝔪.primeToSubgroup) :
    e (residueClassGroup.mk 𝔪 α) =
      (primeToResidueUnits 𝔪 α,
        fun w ↦ unitSignAt K (α : Kˣ) (realPlacesInclusion 𝔪 w)) := by
  change e.toMonoidHom (residueClassGroup.mk 𝔪 α) = _
  rw [he, residueClassGroupHomToFiniteResidueUnitsProdRealSigns_mk]

end Modulus

end NumberField
