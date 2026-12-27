/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch18.Corollary_18_72_NormCoefficient
public import NumberFields_Keune_2023.Ch18.Notation_18_45_Annihilator
public import Mathlib.Data.SetLike.Fintype
public import Mathlib.GroupTheory.Index
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius

@[expose] public section

open scoped ArithmeticFunction.Moebius

noncomputable section

universe u

namespace NumberField

open Classical in

def dualNormCoeff {G : Type u} [Group G] [Fintype G] [IsMulCommutative G] (H : Subgroup G) : ℤ :=
  ∑ H' ∈ (cyclicQuotientSubgroups G).filter (fun H' : Subgroup G ↦ H' ≤ H), μ (H'.relIndex H)

end NumberField
