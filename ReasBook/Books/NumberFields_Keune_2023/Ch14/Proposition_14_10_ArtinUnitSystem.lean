/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Lemma_13_40_OneMod
public import NumberFields_Keune_2023.Ch14.Proposition_14_28_IndexGroup
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Group.TypeTags.Hom
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace NumberField

open ArithmeticProjectiveSystem

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]

variable {L : Type u} [Field L] [NumberField L] [Algebra K L]

theorem normUnitsOneModSubgroup_antitone {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    normUnitsOneModSubgroup 𝔫 L ≤ normUnitsOneModSubgroup 𝔪 L :=
  sup_le_sup_left (oneModSubgroup_antitone h) _

/-- The level projection `f^𝔫_𝔪 : Q_𝔫 → Q_𝔪` of the arithmetic projective system
`𝔪 ↦ Q_𝔪 = Kˣ/N_K^L(Lˣ)K¹_𝔪` attached to a divisibility `𝔪 ≤ 𝔫` of moduli: the homomorphism
induced on the quotients `Q_𝔪` by the identity of `Kˣ`. -/
def artinUnitMapOfLe {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    artinUnitQuotient 𝔫 L →* artinUnitQuotient 𝔪 L :=
  QuotientGroup.map (normUnitsOneModSubgroup 𝔫 L) (normUnitsOneModSubgroup 𝔪 L)
    (MonoidHom.id Kˣ) (normUnitsOneModSubgroup_antitone h)

/-- Normal form for the level projection `f^𝔫_𝔪`: it sends the class of a unit `α` of `K` to the
class of `α`. -/
theorem artinUnitMapOfLe_mk {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) (α : Kˣ) :
    artinUnitMapOfLe h (α : artinUnitQuotient 𝔫 L) = (α : artinUnitQuotient 𝔪 L) := rfl

def artinUnitSystem (K L : Type u) [Field K] [NumberField K] [Field L] [NumberField L]
    [Algebra K L] : ArithmeticProjectiveSystem K where
  obj := fun 𝔪 => AddCommGrpCat.of (Additive (artinUnitQuotient 𝔪.unop L))
  map := fun {_ _} f => AddCommGrpCat.ofHom (artinUnitMapOfLe (leOfHom f.unop)).toAdditive
  map_id := by
    intro m
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change artinUnitMapOfLe (show m.unop ≤ m.unop from le_rfl) (Additive.toMul x) = Additive.toMul x
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (normUnitsOneModSubgroup m.unop L) (Additive.toMul x)
    rw [← ha]
    exact ha
  map_comp := by
    intro m n k f g
    apply AddCommGrpCat.hom_ext
    apply AddMonoidHom.ext
    intro x
    change artinUnitMapOfLe (leOfHom (f ≫ g).unop) (Additive.toMul x) =
      artinUnitMapOfLe (leOfHom g.unop) (artinUnitMapOfLe (leOfHom f.unop) (Additive.toMul x))
    obtain ⟨a,ha⟩ := QuotientGroup.mk'_surjective (normUnitsOneModSubgroup m.unop L) (Additive.toMul x)
    rw [← ha]
    rfl

theorem artinUnitSystem_component (𝔪 : Modulus K) :
    (artinUnitSystem K L).component 𝔪 = AddCommGrpCat.of (Additive (artinUnitQuotient 𝔪 L)) :=
  rfl

/-- Normal form for the transition maps of the arithmetic projective system: `artinUnitSystem K L`
attaches to a divisibility `𝔪 ≤ 𝔫` of moduli the level projection
`f^𝔫_𝔪 = artinUnitMapOfLe`. -/
theorem artinUnitSystem_mapDvd {𝔪 𝔫 : Modulus K} (h : 𝔪 ≤ 𝔫) :
    (artinUnitSystem K L).mapDvd h = AddCommGrpCat.ofHom (artinUnitMapOfLe h).toAdditive := rfl

end Modulus

end NumberField
