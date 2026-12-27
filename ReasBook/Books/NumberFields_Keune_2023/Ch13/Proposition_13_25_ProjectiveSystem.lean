/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_ProjectiveSystem
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open scoped WithZero
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

open ArithmeticProjectiveSystem

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem primeToSubgroup_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    𝔫.primeToSubgroup ≤ 𝔪.primeToSubgroup := by
  intro α hα
  exact coprimeSubgroup_le ((le_iff_dvd 𝔪 𝔫).mp h) hα

/-- Congruence to one for a larger modulus implies congruence for the smaller modulus. -/
theorem oneModSubgroup_antitone_of_le {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    𝔫.oneModSubgroup ≤ 𝔪.oneModSubgroup := by
  intro α ha
  constructor
  · intro p hp
    let P := Associates.mk p.asIdeal
    have hP : Irreducible P := Associates.irreducible_mk.mpr p.irreducible
    have hm : Associates.mk 𝔪.finitePart ≠ 0 := Associates.mk_ne_zero.mpr 𝔪.finitePart_ne_bot
    have hn : Associates.mk 𝔫.finitePart ≠ 0 := Associates.mk_ne_zero.mpr 𝔫.finitePart_ne_bot
    have hmn : Associates.mk 𝔪.finitePart ≤ Associates.mk 𝔫.finitePart :=
      Associates.mk_le_mk_iff_dvd.mpr h.1
    have hpow : P ^ 𝔪.finiteExponent p ≤ Associates.mk 𝔪.finitePart :=
      (Associates.prime_pow_dvd_iff_le hm hP).mpr le_rfl
    have hle : 𝔪.finiteExponent p ≤ 𝔫.finiteExponent p :=
      (Associates.prime_pow_dvd_iff_le hn hP).mp (hpow.trans hmn)
    refine (ha.1 p (lt_of_lt_of_le hp hle)).trans ?_
    exact WithZero.exp_le_exp.mpr (neg_le_neg (Int.ofNat_le.mpr hle))
  · intro v hv hr
    exact ha.2 v (h.2 hv) hr

def residueClassMapOfLe {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    residueClassGroup 𝔫 →* residueClassGroup 𝔪 :=
  QuotientGroup.map (𝔫.oneModSubgroup.subgroupOf 𝔫.primeToSubgroup)
    (𝔪.oneModSubgroup.subgroupOf 𝔪.primeToSubgroup)
    (Subgroup.inclusion (primeToSubgroup_antitone h)) (by
      intro a ha
      exact oneModSubgroup_antitone_of_le h ha)

/-- Normal form for the level projection `f^𝔫_𝔪`: it sends the class of a unit `α` of `K` prime to
`𝔫` to the class of the same unit, viewed as an element of `K_𝔪^*`. -/
theorem residueClassMapOfLe_mk {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) (α : 𝔫.primeToSubgroup) :
    residueClassMapOfLe h (residueClassGroup.mk 𝔫 α) =
      residueClassGroup.mk 𝔪 ⟨(α : Kˣ), primeToSubgroup_antitone h α.2⟩ := rfl

def projectiveResidueClassGroup (K : Type u) [Field K] [NumberField K] :
    ArithmeticProjectiveSystem K where
  obj := fun 𝔪 => AddCommGrpCat.of (Additive (residueClassGroup 𝔪.unop))
  map := fun {_ _} f => AddCommGrpCat.ofHom (residueClassMapOfLe (leOfHom f.unop)).toAdditive
  map_id := by
    intro m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change residueClassMapOfLe (show m.unop ≤ m.unop from le_rfl) (Additive.toMul x) = Additive.toMul x
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective
      (m.unop.oneModSubgroup.subgroupOf m.unop.primeToSubgroup) (Additive.toMul x)
    rw [← ha]
    exact ha
  map_comp := by
    intro m n k f g
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change residueClassMapOfLe (leOfHom (f ≫ g).unop) (Additive.toMul x) =
      residueClassMapOfLe (leOfHom g.unop) (residueClassMapOfLe (leOfHom f.unop) (Additive.toMul x))
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective
      (m.unop.oneModSubgroup.subgroupOf m.unop.primeToSubgroup) (Additive.toMul x)
    rw [← ha]
    rfl

theorem projectiveResidueClassGroup_component (𝔪 : Modulus K) :
    (projectiveResidueClassGroup K).component 𝔪 =
      AddCommGrpCat.of (Additive (residueClassGroup 𝔪)) := rfl

/-- Normal form for the transition maps of the arithmetic projective system:
`projectiveResidueClassGroup` attaches to a divisibility `𝔪 ≤ 𝔫` of moduli the level projection
`f^𝔫_𝔪 = residueClassMapOfLe`. -/
theorem projectiveResidueClassGroup_mapDvd {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    (projectiveResidueClassGroup K).mapDvd h =
      AddCommGrpCat.ofHom (residueClassMapOfLe h).toAdditive := rfl

end Modulus

end NumberField
