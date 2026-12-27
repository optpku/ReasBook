/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_118_FiniteDual
public import NumberFields_Keune_2023.Ch19.Proposition_19_118_Limit

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace NumberField.PontryaginDual

variable {I : Type u} [Preorder I] (F : Iᵒᵖ ⥤ ProfiniteAddGrp.{u})

/-- The cocone sending a character of a finite level to its pullback to the limit. -/
def projectiveLimitCharacterCocone (c : Cone F) : Cocone (finiteDualDiagram F) where
  pt := AddCommGrpCat.of (c.pt →ₜ+ CircleAdd)
  ι :=
    { app := fun i => AddCommGrpCat.ofHom
        { toFun := fun χ => χ.comp (c.π.app (.op i)).hom
          map_zero' := rfl
          map_add' _ _ := rfl }
      naturality := by
        intro i j f
        ext χ
        let χ' : F.obj (.op i) →ₜ+ CircleAdd := χ
        apply ContinuousAddMonoidHom.ext
        intro a
        change χ' ((F.map f.op).hom ((c.π.app (.op j)).hom a)) = χ' ((c.π.app (.op i)).hom a)
        exact congrArg (fun m : c.pt ⟶ F.obj (.op i) => χ' (m.hom a)) (c.w f.op) }

end NumberField.PontryaginDual
