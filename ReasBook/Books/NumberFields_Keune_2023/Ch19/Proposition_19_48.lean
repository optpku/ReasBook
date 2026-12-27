/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Category.TopCat.Limits.Basic

/-! # Proposition 19.35 · Keune, *Number Fields* -/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v u w

namespace TopCat

theorem projectiveLimit_carrier {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max v u}) :
    (limitCone F).pt =
      of {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} := rfl

theorem projectiveLimit_topology {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max v u}) :
    (limitCone F).pt.str =
      (of (∀ j : J, F.obj j)).str.induced
        (fun u : {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} ↦
          (u : ∀ j : J, F.obj j)) := rfl

/-- Membership form of the compatible-family carrier of `TopCat.limitCone F`: a point of the
product `∏ᵢ F.obj i` is a thread of the limit exactly when it is compatible with every
transition map, i.e. `F.map f (u i) = u j` for every `f : i ⟶ j`. -/
theorem mem_projectiveLimit_carrier {J : Type v} [Category.{w} J] (F : J ⥤ TopCat.{max v u})
    (u : ∀ j : J, F.obj j) :
    (u ∈ {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j}) ↔
      (∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j) := Iff.rfl

theorem isInducing_projectiveLimit_carrier {J : Type v} [Category.{w} J]
    (F : J ⥤ TopCat.{max v u}) :
    Topology.IsInducing
      (fun u : {u : ∀ j : J, F.obj j | ∀ {i j : J} (f : i ⟶ j), F.map f (u i) = u j} ↦
        (u : ∀ j : J, F.obj j)) := Topology.IsInducing.subtypeVal

/-- Each projection `limit.π F j` from the projective limit to the component `F.obj j` is
continuous, a composition of the embedding into the product with the coordinate projection. -/
theorem continuous_projectiveLimit_π {J : Type v} [Category.{w} J]
    (F : J ⥤ TopCat.{max v u}) (j : J) :
    Continuous ((limitCone F).π.app j).hom := ((limitCone F).π.app j).hom.continuous

end TopCat
