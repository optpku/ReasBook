/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch12.Example_12_68_Norm
public import Mathlib.Algebra.MonoidAlgebra.Defs

@[expose] public section

noncomputable section

open scoped MonoidAlgebra

universe u v

namespace MonoidAlgebra

variable {G : Type v} [Group G] [Fintype G]

def normElementMap (R : Type u) [Semiring R] (H : Subgroup G) : MonoidAlgebra R G :=
  by classical exact ∑ h : H, single (h : G) (1 : R)

end MonoidAlgebra
