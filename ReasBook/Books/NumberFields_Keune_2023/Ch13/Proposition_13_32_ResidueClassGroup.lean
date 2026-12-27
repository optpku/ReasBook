/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Group.Subgroup.Map
public import Mathlib.Algebra.Group.Units.Hom
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.RingTheory.ClassGroup.Basic

@[expose] public section

open scoped NumberField nonZeroDivisors WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

variable {K : Type u} [Field K] [NumberField K]

namespace Modulus

def primeToSubgroup (𝔪 : Modulus K) : Subgroup Kˣ :=
  𝔪.coprimeSubgroup.comap (toPrincipalIdeal (𝓞 K) K)

theorem valuation_toPrincipalIdeal (p : HeightOneSpectrum (𝓞 K)) (a : Kˣ) :
    p.valuation K (a : K) =
      WithZero.exp (-FractionalIdeal.count K p
        (toPrincipalIdeal (𝓞 K) K a : FractionalIdeal (𝓞 K)⁰ K)) := by
  obtain ⟨⟨r, t⟩, hrt⟩ := IsLocalization.surj (nonZeroDivisors (𝓞 K)) (a : K)
  have hx : (a : K) = IsLocalization.mk' K r t :=
    IsLocalization.eq_mk'_iff_mul_eq.mpr hrt
  have ht : t.1 ≠ 0 := nonZeroDivisors.ne_zero t.2
  have hr : r ≠ 0 := by
    intro h
    exact a.ne_zero (by simpa [hx, h])
  have hfrac : (toPrincipalIdeal (𝓞 K) K a : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.spanSingleton (𝓞 K)⁰ ((t : 𝓞 K) : K)⁻¹ *
        ((Ideal.span {r} : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
    rw [coe_toPrincipalIdeal, hx, IsFractionRing.mk'_eq_div, FractionalIdeal.coeIdeal_span_singleton,
      FractionalIdeal.spanSingleton_mul_spanSingleton, div_eq_inv_mul]
  rw [FractionalIdeal.count_well_defined K p (Units.ne_zero _) hfrac, hx,
    p.valuation_of_mk', p.intValuation_if_neg hr, p.intValuation_if_neg ht, ← WithZero.exp_sub]
  congr 1
  ring

theorem oneModSubgroup_le_primeToSubgroup (𝔪 : Modulus K) :
    𝔪.oneModSubgroup ≤ 𝔪.primeToSubgroup := by
  intro α hα p hp
  have hv := hα.1 p hp
  have he : WithZero.exp (-(𝔪.finiteExponent p : ℤ)) < (1 : ℤᵐ⁰) := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have heq := (p.valuation K).map_eq_of_sub_lt
    ((hv.trans_lt he).trans_eq (map_one (p.valuation K)).symm)
  rw [map_one, valuation_toPrincipalIdeal p α, ← WithZero.exp_zero, WithZero.exp_inj] at heq
  omega

def oneModUnitsSubgroup (𝔪 : Modulus K) : Subgroup (𝓞 K)ˣ :=
  𝔪.oneModSubgroup.comap (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K))

abbrev residueClassGroup (𝔪 : Modulus K) : Type u :=
  ↥𝔪.primeToSubgroup ⧸ (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup)

def residueClassGroup.mk (𝔪 : Modulus K) : 𝔪.primeToSubgroup →* 𝔪.residueClassGroup :=
  QuotientGroup.mk' (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup)

def principalIdealHom (𝔪 : Modulus K) : 𝔪.primeToSubgroup →* 𝔪.coprimeSubgroup :=
  ((toPrincipalIdeal (𝓞 K) K).comp 𝔪.primeToSubgroup.subtype).codRestrict 𝔪.coprimeSubgroup
    (fun α ↦ Subgroup.mem_comap.mp α.2)

end Modulus

end NumberField
