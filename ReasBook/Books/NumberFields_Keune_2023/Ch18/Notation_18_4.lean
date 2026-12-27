/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def nontrivialCyclicSubgroups (G : Type u) [Group G] [Fintype G] : Finset (Subgroup G) :=
  (cyclicSubgroups G).filter (fun H : Subgroup G ↦ H ≠ ⊥)

end NumberField
