/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch19.Proposition_19_109_DoubleDual
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic

@[expose] public section

universe u

open CategoryTheory

namespace NumberField.PontryaginDual

variable {I : Type u} [Preorder I]

/-- The direct system of continuous duals associated with a projective system. -/
def finiteDualDiagram (F : Iᵒᵖ ⥤ ProfiniteAddGrp.{u}) : I ⥤ AddCommGrpCat.{u} where
  obj i := AddCommGrpCat.of ((F.obj (.op i)) →ₜ+ CircleAdd)
  map f := AddCommGrpCat.ofHom
    { toFun := fun χ => χ.comp (F.map f.op).hom
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id i := by
    ext χ a
    change χ ((F.map (𝟙 (Opposite.op i))).hom a) = χ a
    rw [F.map_id, ProfiniteAddGrp.hom_id]
    rfl
  map_comp f g := by
    ext χ a
    change χ ((F.map (g.op ≫ f.op)).hom a) = χ ((F.map f.op).hom ((F.map g.op).hom a))
    rw [F.map_comp, ProfiniteAddGrp.hom_comp]
    rfl

end NumberField.PontryaginDual
