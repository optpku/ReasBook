/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_31
public import Mathlib.GroupTheory.Index
public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Category.Grp.FiniteGrp

@[expose] public section

noncomputable section

universe u

namespace NumberField

open CategoryTheory

/-- The norm-relation group `NR(G) = ker π_G` of a finite group `G`, phrased for an object of the
category `FiniteGrp`; the `Fintype` instance required by `NR` is supplied as `Fintype.ofFinite`. -/
abbrev normRelationGroup (G : FiniteGrp.{u}) :
    AddSubgroup (FreeAbelianGroup (Subgroup G)) :=
  @normRelation G _ (Fintype.ofFinite G)

def normRelationMapHom {G₁ G₂ : FiniteGrp.{u}} (f : G₁ ⟶ G₂) :
    normRelationGroup G₁ →+ normRelationGroup G₂ :=
  @normRelationMap G₁ G₂ _ (Fintype.ofFinite G₁) _ (Fintype.ofFinite G₂)
    (ConcreteCategory.hom f)

theorem card_inf_ker_comp {G₁ G₂ G₃ : Type u} [Group G₁] [Group G₂] [Group G₃]
    (f : G₁ →* G₂) (g : G₂ →* G₃) (U : Subgroup G₁) :
    Nat.card (U ⊓ MonoidHom.ker (g.comp f) : Subgroup G₁) =
      Nat.card (U ⊓ MonoidHom.ker f : Subgroup G₁) *
        Nat.card (U.map f ⊓ MonoidHom.ker g : Subgroup G₂) := by
  let V := U ⊓ (g.comp f).ker
  let W := U.map f ⊓ g.ker
  let b : V →* W := (f.comp V.subtype).codRestrict _ fun x => ⟨⟨x, x.2.1, rfl⟩, x.2.2⟩
  have hb : Function.Surjective b := by
    rintro ⟨y, ⟨x, hx, rfl⟩, hy⟩
    exact ⟨⟨x, hx, hy⟩, rfl⟩
  let e : b.ker ≃ (U ⊓ f.ker : Subgroup G₁) :=
    { toFun := fun x => ⟨x.1.1, x.1.2.1, congrArg Subtype.val x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1, show g (f x.1) = 1 by rw [show f x.1 = 1 from x.2.2, map_one]⟩,
        Subtype.ext x.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hcard := b.ker.card_mul_index
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr hb, Subgroup.card_top, Nat.card_congr e] at hcard
  exact hcard.symm

theorem sigmaMap_comp_basis {G₁ G₂ G₃ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group G₃] [Fintype G₃] (f : G₁ →* G₂) (g : G₂ →* G₃) (U : Subgroup G₁) :
    sigmaMap g (sigmaMap f (FreeAbelianGroup.of U)) =
      sigmaMap (g.comp f) (FreeAbelianGroup.of U) := by
  rw [sigmaMap_of, map_zsmul, sigmaMap_of, sigmaMap_of, smul_smul, Subgroup.map_map,
    card_inf_ker_comp, Nat.cast_mul]

theorem sigmaMap_comp {G₁ G₂ G₃ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group G₃] [Fintype G₃] (f : G₁ →* G₂) (g : G₂ →* G₃)
    (x : FreeAbelianGroup (Subgroup G₁)) :
    sigmaMap g (sigmaMap f x) = sigmaMap (g.comp f) x := by
  have h : (sigmaMap g).comp (sigmaMap f) = sigmaMap (g.comp f) :=
    FreeAbelianGroup.lift_ext _ _ (sigmaMap_comp_basis f g)
  exact DFunLike.congr_fun h x

theorem normRelationMap_comp {G₁ G₂ G₃ : Type u} [Group G₁] [Fintype G₁] [Group G₂] [Fintype G₂]
    [Group G₃] [Fintype G₃] (f : G₁ →* G₂) (g : G₂ →* G₃) (x : normRelation G₁) :
    normRelationMap (g.comp f) x = normRelationMap g (normRelationMap f x) := by
  apply Subtype.ext
  exact (sigmaMap_comp f g x.1).symm

/-- The identity law of the norm-relation functor: `NR(1_G) = 1_{NR(G)}`. -/
theorem normRelationMap_id {G : Type u} [Group G] [Fintype G] (x : normRelation G) :
    normRelationMap (MonoidHom.id G) x = x := by
  have h : sigmaMap (MonoidHom.id G) = AddMonoidHom.id _ := by
    apply FreeAbelianGroup.lift_ext
    intro U
    rw [sigmaMap_of]
    simp
  apply Subtype.ext
  exact DFunLike.congr_fun h x.1

def normRelationFunctor : FiniteGrp.{u} ⥤ Ab.{u} where
  obj G := AddCommGrpCat.of (normRelationGroup G)
  map f := AddCommGrpCat.ofHom (normRelationMapHom f)
  map_id G := by
    letI := Fintype.ofFinite G
    apply ConcreteCategory.hom_ext
    intro x
    exact normRelationMap_id x
  map_comp {G₁ G₂ G₃} f g := by
    letI := Fintype.ofFinite G₁
    letI := Fintype.ofFinite G₂
    letI := Fintype.ofFinite G₃
    apply ConcreteCategory.hom_ext
    intro x
    exact normRelationMap_comp (G₁ := ↥G₁) (G₂ := ↥G₂) (G₃ := ↥G₃)
      (show G₁ →* G₂ from ConcreteCategory.hom f) (show G₂ →* G₃ from ConcreteCategory.hom g) x

/-- The object map of `normRelationFunctor`: the functor sends a finite group `G` to the abelian
group `NR(G)` of norm relations, as an object of `Ab`. -/
theorem normRelationFunctor_obj (G : FiniteGrp.{u}) :
    normRelationFunctor.obj G = AddCommGrpCat.of (normRelationGroup G) := rfl

/-- The morphism map of `normRelationFunctor`: the functor sends a morphism `f : G₁ ⟶ G₂` of
finite groups to the induced restricted homomorphism `f_* : NR(G₁) → NR(G₂)`. -/
theorem normRelationFunctor_map {G₁ G₂ : FiniteGrp.{u}} (f : G₁ ⟶ G₂) :
    normRelationFunctor.map f = AddCommGrpCat.ofHom (normRelationMapHom f) := rfl

end NumberField
