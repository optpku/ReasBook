/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

noncomputable section

namespace RealQuadratic

def omega (m : ℕ) : ℝ :=
  if m % 4 = 1 then (1 + Real.sqrt (m : ℝ)) / 2 else Real.sqrt (m : ℝ)

end RealQuadratic
