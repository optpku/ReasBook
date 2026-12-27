/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch1.Exercise_1_129_QuadraticField
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

noncomputable section

namespace QuadraticField

def omega (m : ℤ) : QuadraticField m :=
  if m % 4 = 1 then algebraMap ℚ (QuadraticField m) (1 / 2) * (1 + sqrt m) else sqrt m

end QuadraticField
