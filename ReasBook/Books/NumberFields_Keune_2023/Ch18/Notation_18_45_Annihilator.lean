/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.Group.Submonoid.Operations
public import Mathlib.Data.Complex.Basic
public import Mathlib.GroupTheory.Index

@[expose] public section

noncomputable section

universe u

namespace NumberField

def annihilator {G : Type u} [Group G] (H : Subgroup G) : Subgroup (G →* ℂˣ) :=
  (MonoidHom.restrictHom H ℂˣ).ker

end NumberField
