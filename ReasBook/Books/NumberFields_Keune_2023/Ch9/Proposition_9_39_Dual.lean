/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u

variable {C : Type u} [Category.{v} C]

namespace CategoryTheory

namespace Square

theorem isBicartesian_op_of_bicartesian {W X Y Z : C} {f : W ⟶ X} {g : W ⟶ Y} {h : X ⟶ Z}
    {i : Y ⟶ Z} (hsq : BicartesianSq f g h i) :
    BicartesianSq i.op h.op g.op f.op :=
  { hsq.toIsPushout.op, hsq.toIsPullback.op with }

end Square

end CategoryTheory
