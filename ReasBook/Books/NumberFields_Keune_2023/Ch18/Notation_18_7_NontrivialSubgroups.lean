/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Algebra.Group.Subgroup.Finite
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.Algebra.Group.Subgroup.Lattice

@[expose] public section

noncomputable section

universe u

namespace NumberField

open Classical in

def nontrivialSubgroups (G : Type u) [Group G] [Fintype G] : Finset (Subgroup G) :=
  Finset.univ.filter (fun H : Subgroup G ↦ H ≠ ⊥)

end NumberField
