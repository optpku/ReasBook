/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional
public import Mathlib.GroupTheory.Subgroup.Center

@[expose] public section

universe u

namespace NumberField

def UniqueSubgroupOfOrder (G : Type u) [Group G] (p : ℕ) (H : Subgroup G) : Prop :=
  ∀ K : Subgroup G, Nat.card K = p → K = H

end NumberField
