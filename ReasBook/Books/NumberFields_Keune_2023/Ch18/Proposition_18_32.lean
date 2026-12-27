/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_32_Functor

/-! # Proposition 18.17 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

universe u

namespace NumberField

open CategoryTheory

theorem normRelationFunctor_obj_eq (G : FiniteGrp.{u}) :
    normRelationFunctor.obj G = AddCommGrpCat.of (normRelationGroup G) :=
  normRelationFunctor_obj G

theorem normRelationFunctor_map_eq {G₁ G₂ : FiniteGrp.{u}} (f : G₁ ⟶ G₂) :
    normRelationFunctor.map f = AddCommGrpCat.ofHom (normRelationMapHom f) :=
  normRelationFunctor_map f

theorem normRelationFunctor_map_id_law (G : FiniteGrp.{u}) :
    normRelationFunctor.map (𝟙 G) = 𝟙 (normRelationFunctor.obj G) := normRelationFunctor.map_id G

theorem normRelationFunctor_map_comp_law {G₁ G₂ G₃ : FiniteGrp.{u}}
    (f : G₁ ⟶ G₂) (g : G₂ ⟶ G₃) :
    normRelationFunctor.map (f ≫ g) = normRelationFunctor.map f ≫ normRelationFunctor.map g := normRelationFunctor.map_comp f g

theorem normRelationFunctor_sigmaMap_comp {G₁ G₂ G₃ : Type u} [Group G₁]
    [Fintype G₁] [Group G₂] [Fintype G₂] [Group G₃] [Fintype G₃] (f : G₁ →* G₂)
    (g : G₂ →* G₃) (U : Subgroup G₁) :
    sigmaMap g (sigmaMap f (FreeAbelianGroup.of U)) =
      sigmaMap (g.comp f) (FreeAbelianGroup.of U) :=
  sigmaMap_comp_basis f g U

end NumberField
