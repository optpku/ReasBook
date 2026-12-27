/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_24_ProjectiveSystem
public import NumberFields_Keune_2023.Ch13.Proposition_13_32_ResidueClassGroup
public import NumberFields_Keune_2023.Ch13.Proposition_13_25_ProjectiveSystem
public import Mathlib.Algebra.Category.Grp.Basic

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace NumberField

open ArithmeticProjectiveSystem

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

theorem oneModSubgroup_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    𝔫.oneModSubgroup ≤ 𝔪.oneModSubgroup := oneModSubgroup_antitone_of_le h

/-- The transition map `g^𝔫_𝔪 : K_𝔫^1 →* K_𝔪^1` of the arithmetic projective system
`𝔪 ↦ K_𝔪^1` attached to a divisibility `𝔪 ≤ 𝔫` of moduli: the inclusion of subgroups of `Kˣ`
induced by the antitonicity `K_𝔫^1 ≤ K_𝔪^1`. -/
def oneModSubgroupMapOfLe {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    𝔫.oneModSubgroup →* 𝔪.oneModSubgroup :=
  Subgroup.inclusion (oneModSubgroup_antitone h)

def projectiveOneModSubgroup (K : Type u) [Field K] [NumberField K] :
    ArithmeticProjectiveSystem K where
  obj := fun 𝔪 => AddCommGrpCat.of (Additive (oneModSubgroup 𝔪.unop))
  map := fun {_ _} f => AddCommGrpCat.ofHom (oneModSubgroupMapOfLe (leOfHom f.unop)).toAdditive
  map_id := by
    intro m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl
  map_comp := by
    intro m n k f g
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    rfl

theorem projectiveOneModSubgroup_component (𝔪 : Modulus K) :
    (projectiveOneModSubgroup K).component 𝔪 =
      AddCommGrpCat.of (Additive (oneModSubgroup 𝔪)) := rfl

/-- Normal form for the transition maps of the arithmetic projective system:
`projectiveOneModSubgroup` attaches to a divisibility `𝔪 ≤ 𝔫` of moduli the inclusion
`g^𝔫_𝔪 : K_𝔫^1 →* K_𝔪^1` of subgroups of `Kˣ`. -/
theorem projectiveOneModSubgroup_mapDvd {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    (projectiveOneModSubgroup K).mapDvd h =
      AddCommGrpCat.ofHom (oneModSubgroupMapOfLe h).toAdditive := rfl

end Modulus

end NumberField
