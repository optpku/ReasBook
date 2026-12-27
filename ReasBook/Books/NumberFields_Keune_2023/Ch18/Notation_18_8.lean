/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import Mathlib.Algebra.Group.Subgroup.Defs

@[expose] public section

noncomputable section

namespace NumberField

open Classical in

def normalCyclicQuotientSubgroups (G : Type*) [Group G] [Fintype G] : Finset (Subgroup G) :=
  Finset.univ.filter fun H => ∃ h : H.Normal, letI := h; IsCyclic (G ⧸ H)

end NumberField
