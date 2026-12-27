/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Proposition_18_133_Exceptional
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

open scoped ArithmeticFunction.Moebius

noncomputable section

universe u

namespace NumberField

open Classical in

def cyclicSubgroups (G : Type u) [Group G] [Fintype G] : Finset (Subgroup G) :=
  Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic H)

open Classical in

def normCoeff {G : Type u} [Group G] [Fintype G] (H : Subgroup G) : ℤ :=
  ∑ H' ∈ (cyclicSubgroups G).filter (fun H' : Subgroup G ↦ H ≤ H'), μ (H.relIndex H')

open Classical in

def cyclicQuotientSubgroups (G : Type u) [Group G] [Fintype G] [IsMulCommutative G] :
    Finset (Subgroup G) :=
  Finset.univ.filter (fun H : Subgroup G ↦ IsCyclic (G ⧸ H))

end NumberField
