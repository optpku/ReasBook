/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Proposition_17_24_RealIndex
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section UpperNumberingAt

variable {G : Type u} [Group G]

def upperRamificationAt (V : ℝ → Subgroup G) (ψ : ℝ → ℝ) (x : ℝ) : Subgroup G :=
  V (ψ x)

end UpperNumberingAt

end Ramification

end NumberField
