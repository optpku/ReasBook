/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u

namespace MonoidAlgebra

variable {G : Type u} [Group G] [Fintype G]

def normElement (H : Subgroup G) : ℤ[G] :=
  by classical exact ∑ h : H, of ℤ G (h : G)

end MonoidAlgebra
