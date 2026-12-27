/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Proposition_13_25_ProjectiveSystem
public import NumberFields_Keune_2023.Ch13.Proposition_13_35
public import Mathlib.Tactic.Group

/-! # Corollary 13.7 · Keune, *Number Fields* -/

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem residueClassMapOfLe_surjective_mk {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) (β : 𝔪.primeToSubgroup) :
    ∃ α : 𝔫.primeToSubgroup,
      residueClassMapOfLe h (residueClassGroup.mk 𝔫 α) = residueClassGroup.mk 𝔪 β := by
  let J : 𝔪.coprimeSubgroup := ⟨toPrincipalIdeal (𝓞 K) K β.1, β.2⟩
  obtain ⟨a, ha, hI⟩ := exists_oneMod_mul_toPrincipalIdeal_mem_coprimeSubgroup h J
  let α : 𝔫.primeToSubgroup := ⟨β.1 * a, by
    change toPrincipalIdeal (𝓞 K) K (β.1 * a) ∈ 𝔫.coprimeSubgroup
    rw [map_mul]
    exact hI⟩
  refine ⟨α, ?_⟩
  rw [residueClassMapOfLe_mk]
  let x : 𝔪.primeToSubgroup := ⟨α.1, primeToSubgroup_antitone h α.2⟩
  have hx : β⁻¹ * x ∈ 𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup := by
    change β.1⁻¹ * (β.1 * a) ∈ 𝔪.oneModSubgroup
    simpa only [inv_mul_cancel_left] using ha
  have hx' : residueClassGroup.mk 𝔪 (β⁻¹ * x) = 1 := (QuotientGroup.eq_one_iff _).mpr hx
  rw [map_mul, map_inv] at hx'
  exact (inv_mul_eq_one.mp hx').symm

theorem residueClassMapOfLe_surjective {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    Function.Surjective (residueClassMapOfLe h) := by
  intro c
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective
    (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup) c
  obtain ⟨a, ha⟩ := residueClassMapOfLe_surjective_mk h b
  exact ⟨residueClassGroup.mk 𝔫 a, ha⟩

end Modulus

end NumberField
