/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import Mathlib.Algebra.QuadraticDiscriminant

@[expose] public section

noncomputable section

namespace RealQuadratic

def IsVmTriple (D : ℤ) (a b c : ℤ) : Prop :=
  0 < a ∧ discrim a b c = D ∧ -a ≤ b ∧ b < a ∧ a ≤ c ∧ (0 < b → a < c)

def Vm (D : ℤ) : Set (ℤ × ℤ × ℤ) := {p | IsVmTriple D p.1 p.2.1 p.2.2}

end RealQuadratic
