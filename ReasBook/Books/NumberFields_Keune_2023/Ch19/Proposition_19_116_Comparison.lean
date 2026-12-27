/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_109_Profinite

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace NumberField.PontryaginDual.ColimitCharacter

variable {I : Type u} [Category.{u} I] (A : I ⥤ AddCommGrpCat.{u})
  [∀ i, TopologicalSpace (A.obj i)]

/-- The compatible families in the character system of `A`. -/
def compatibleCharacters : AddSubgroup (∀ i, AdditiveDual (A.obj i)) where
  carrier := {χ | ∀ ⦃i j : I⦄ (f : i ⟶ j) (a : A.obj i),
    χ j ((A.map f).hom a) = χ i a}
  zero_mem' := by intro i j f a; rfl
  add_mem' := by
    intro χ ψ hχ hψ i j f a
    change χ j ((A.map f).hom a) + ψ j ((A.map f).hom a) = χ i a + ψ i a
    rw [hχ f a, hψ f a]
  neg_mem' := by
    intro χ hχ i j f a
    change -χ j ((A.map f).hom a) = -χ i a
    rw [hχ f a]

variable [∀ i, DiscreteTopology (A.obj i)]

/-- The homomorphism induced by the structural maps of a cocone, `χ ↦ (χ ∘ qᵢ)ᵢ`. -/
def family (c : Cocone A) [TopologicalSpace c.pt] :
    AdditiveDual c.pt →+ compatibleCharacters A where
  toFun χ := ⟨fun i => χ.comp ⟨(c.ι.app i).hom, continuous_of_discreteTopology⟩, by
    intro i j f a
    change χ ((c.ι.app j).hom ((A.map f).hom a)) = χ ((c.ι.app i).hom a)
    exact congrArg χ (DFunLike.congr_fun (congrArg AddCommGrpCat.Hom.hom (c.w f)) a)⟩
  map_zero' := rfl
  map_add' _ _ := rfl

theorem family_apply (c : Cocone A) [TopologicalSpace c.pt]
    (χ : AdditiveDual c.pt) (i : I) (a : A.obj i) :
    (family A c χ).val i a = χ ((c.ι.app i).hom a) :=
  rfl

/-- A compatible family of characters is a cocone to the additive circle, lifted to the
universe of the diagram. -/
def characterCocone (χ : compatibleCharacters A) : Cocone A where
  pt := AddCommGrpCat.of (ULift.{u} CircleAdd)
  ι :=
    { app := fun i => AddCommGrpCat.ofHom
        (AddEquiv.ulift.symm.toAddMonoidHom.comp (χ.val i).toAddMonoidHom)
      naturality := by
        intro i j f
        ext a
        exact congrArg ULift.up (χ.property f a) }

theorem family_bijective (c : Cocone A) (hc : IsColimit c)
    [TopologicalSpace c.pt] [DiscreteTopology c.pt] :
    Function.Bijective (family A c) := by
  constructor
  · intro χ ψ h
    have hh :
        (AddCommGrpCat.ofHom
          (AddEquiv.ulift.symm.toAddMonoidHom.comp χ.toAddMonoidHom) :
            c.pt ⟶ AddCommGrpCat.of (ULift.{u} CircleAdd)) =
        AddCommGrpCat.ofHom
          (AddEquiv.ulift.symm.toAddMonoidHom.comp ψ.toAddMonoidHom) := by
      apply hc.hom_ext
      intro i
      ext a
      exact congrArg (fun χ => χ.val i a) h
    ext a
    exact congrArg (fun f : c.pt ⟶ AddCommGrpCat.of (ULift.{u} CircleAdd) =>
      (f.hom a).down) hh
  · intro χ
    let lift : AdditiveDual c.pt :=
      ⟨AddEquiv.ulift.toAddMonoidHom.comp (hc.desc (characterCocone A χ)).hom,
        continuous_of_discreteTopology⟩
    refine ⟨lift, ?_⟩
    apply Subtype.ext
    funext i
    ext a
    exact congrArg (fun f : A.obj i ⟶ AddCommGrpCat.of (ULift.{u} CircleAdd) =>
      (f.hom a).down) (hc.fac (characterCocone A χ) i)

end NumberField.PontryaginDual.ColimitCharacter
