/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_Modulus
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

noncomputable def RayClassGroup.transition {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    𝔫.RayClassGroup →* 𝔪.RayClassGroup :=
  QuotientGroup.map (𝔫.raySubgroup.subgroupOf 𝔫.coprimeSubgroup)
    (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup)
    (Subgroup.inclusion (Modulus.coprimeSubgroup_le h)) (by
      change ∀ ⦃I : 𝔫.coprimeSubgroup⦄, I.1 ∈ 𝔫.raySubgroup → I.1 ∈ 𝔪.raySubgroup
      rintro I ⟨a, ha, haI⟩
      refine ⟨a, ?_, haI⟩
      constructor
      · intro p hp
        let P := Associates.mk p.asIdeal
        have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
        have hm : Associates.mk 𝔪.finitePart ≠ 0 :=
          Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot
        have hn : Associates.mk 𝔫.finitePart ≠ 0 :=
          Associates.mk_ne_zero.mpr 𝔫.finitePart_ne_bot
        have hmn : Associates.mk 𝔪.finitePart ≤ Associates.mk 𝔫.finitePart :=
          Associates.mk_le_mk_iff_dvd.mpr h.1
        have hpow : P ^ 𝔪.finiteExponent p ≤ Associates.mk 𝔪.finitePart :=
          (Associates.prime_pow_dvd_iff_le hm hP).mpr le_rfl
        have hle : 𝔪.finiteExponent p ≤ 𝔫.finiteExponent p :=
          (Associates.prime_pow_dvd_iff_le hn hP).mp (hpow.trans hmn)
        refine (ha.1 p (lt_of_lt_of_le hp hle)).trans ?_
        apply WithZero.exp_le_exp.mpr
        exact neg_le_neg (Int.ofNat_le.mpr hle)
      · intro v hv hr
        exact ha.2 v (h.2 hv) hr)

/-- The value of the transition map on the class `RayClassGroup.mk 𝔫 I` of a fractional ideal `I`
relatively prime to `𝔫₀`: it is the class of `I` modulo `𝔪`, regarded as an ideal relatively prime
to `𝔪₀` through the inclusion `I_𝔫 ≤ I_𝔪`. -/
theorem RayClassGroup.transition_mk {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫)
    (I : 𝔫.coprimeSubgroup) :
    RayClassGroup.transition h (RayClassGroup.mk 𝔫 I) =
      RayClassGroup.mk 𝔪 ⟨(I : (FractionalIdeal (𝓞 K)⁰ K)ˣ), coprimeSubgroup_le h I.2⟩ := by
  rfl

/-- The transition map attached to the relation `𝔪 ≤ 𝔪` is the identity of `Cℓ_𝔪(K)`, so that
the ray class groups form a functor on the divisibility order of moduli. -/
theorem RayClassGroup.transition_id (𝔪 : Modulus K) :
    RayClassGroup.transition (le_refl 𝔪) = MonoidHom.id 𝔪.RayClassGroup := by
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk'_surjective (𝔪.raySubgroup.subgroupOf 𝔪.coprimeSubgroup) x
  rfl

/-- The transition maps of ray class groups are compatible with composition of the divisibility
relations: for `𝔪 ≤ 𝔫 ≤ 𝔩` the composite `Cℓ_𝔩(K) → Cℓ_𝔫(K) → Cℓ_𝔪(K)` is the transition map
attached to `𝔪 ≤ 𝔩`. -/
theorem RayClassGroup.transition_comp {𝔪 𝔫 𝔩 : Modulus K} (h₁ : 𝔪 ≤ 𝔫) (h₂ : 𝔫 ≤ 𝔩) :
    (RayClassGroup.transition h₁).comp (RayClassGroup.transition h₂) =
      RayClassGroup.transition (le_trans h₁ h₂) := by
  apply MonoidHom.ext
  intro x
  obtain ⟨I,rfl⟩ := QuotientGroup.mk'_surjective (𝔩.raySubgroup.subgroupOf 𝔩.coprimeSubgroup) x
  rfl

end Modulus

end NumberField
