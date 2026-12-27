/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.CategoryTheory.Limits.Types.Limits

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w

namespace Ch19

noncomputable abbrev ProjectiveLimit {C : Type u} [Category.{w} C] {J : Type v} [Category.{v} J]
    (F : J ⥤ C) [HasLimit F] : C :=
  limit F

noncomputable def projectiveLimit_π {C : Type u} [Category.{w} C] {J : Type v} [Category.{v} J]
    (F : J ⥤ C) [HasLimit F] (j : J) : ProjectiveLimit F ⟶ F.obj j :=
  limit.π F j

end Ch19
