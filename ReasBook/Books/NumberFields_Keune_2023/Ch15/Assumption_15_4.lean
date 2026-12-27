/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.ReasLib.GroupTheory.NthTorsion
public import NumberFields_Keune_2023.Ch13.Definition_13_54
public import NumberFields_Keune_2023.Ch14.Definition_14_61
public import NumberFields_Keune_2023.Ch15.Theorem_15_13
public import NumberFields_Keune_2023.Ch15.Exercise_15_134_Kummer
public import Mathlib.NumberTheory.Cyclotomic.Basic
public import NumberFields_Keune_2023.Ch15.Theorem_15_13_ClassField
public import Mathlib.Algebra.Group.Subgroup.Pointwise

@[expose] public section

noncomputable section

universe u

namespace NumberField

def nthPowerSubgroup {HK : Type u} [CommGroup HK] (n : ℕ) (Hm : Subgroup HK) : Subgroup HK :=
  Hm.map (powMonoidHom n)

end NumberField
