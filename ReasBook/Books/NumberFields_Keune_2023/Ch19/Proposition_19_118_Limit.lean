/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Limits

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits

namespace NumberField.PontryaginDual

variable {I : Type u} [Preorder I]

/-- The inverse limit of the projective system, equipped with its profinite topology. -/
noncomputable abbrev projectiveLimitAdd (F : Iᵒᵖ ⥤ ProfiniteAddGrp.{u}) :=
  limit F

/-- The continuous projection from the inverse limit to the `i`-th level. -/
noncomputable abbrev projectiveLimitProj (F : Iᵒᵖ ⥤ ProfiniteAddGrp.{u}) (i : I) :=
  limit.π F (.op i)

end NumberField.PontryaginDual
