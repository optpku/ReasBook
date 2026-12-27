/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch13.Definition_13_112
public import NumberFields_Keune_2023.Ch20.Theorem_20_36_RayClassGroup
public import NumberFields_Keune_2023.Ch13.Proposition_13_63
public import NumberFields_Keune_2023.Ch13.Proposition_13_115_Artin
public import Mathlib.Algebra.Group.Action.End

@[expose] public section

open scoped NumberField nonZeroDivisors
open IsDedekindDomain

noncomputable section

universe u

namespace NumberField

namespace Modulus

variable {K : Type u} [Field K] [NumberField K]
variable {L : Type u} [Field L] [NumberField L] [Algebra K L] [FiniteDimensional K L]
  [IsAbelianGalois K L]

def galoisMulPerm (g : Gal(L/K)) : Equiv.Perm (Gal(L/K)) where
  toFun h := g * h
  invFun h := g⁻¹ * h
  left_inv h := by simp
  right_inv h := by simp

end Modulus

end NumberField
