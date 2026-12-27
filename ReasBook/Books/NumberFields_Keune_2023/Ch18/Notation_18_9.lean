/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Notation_18_8
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def properNormalCyclicQuotientSubgroups (G : Type*) [Group G] [Fintype G] : Finset (Subgroup G) :=
  (normalCyclicQuotientSubgroups G).filter (fun H => H ≠ ⊤)

open Classical in

def properCyclicQuotientSubgroups (G : Type u) [Group G] [Fintype G] [IsMulCommutative G] :
    Finset (Subgroup G) :=
  (cyclicQuotientSubgroups G).filter (fun H ↦ H ≠ ⊤)

end NumberField
