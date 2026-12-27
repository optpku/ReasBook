/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

universe u

namespace NumberField

open Classical in

def StronglyExceptional (G : Type u) [Group G] [Fintype G] : Prop :=
  ∀ H : Subgroup G, H ≠ ⊥ → Exceptional H

end NumberField
