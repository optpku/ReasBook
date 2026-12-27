/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch15.Proposition_15_19_KummerPower
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Defs

@[expose] public section

noncomputable section

namespace NumberField

abbrev unitsModNthPowers (K : Type u) [Field K] (n : ℕ) : Type u :=
  Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range

def finiteSubgroupsOfUnitsModNthPowers (K : Type u) [Field K] (n : ℕ) : Type u :=
  {A : Subgroup (unitsModNthPowers K n) // Finite A}

def subgroupOfUnitsToQuotient (K : Type u) [Field K] (n : ℕ) (A : Subgroup Kˣ) :
    Subgroup (unitsModNthPowers K n) :=
  A.map (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)

def quotientSubgroupToUnits (K : Type u) [Field K] (n : ℕ)
    (A : Subgroup (unitsModNthPowers K n)) : Subgroup Kˣ :=
  A.comap (QuotientGroup.mk' (powMonoidHom n : Kˣ →* Kˣ).range)

end NumberField
