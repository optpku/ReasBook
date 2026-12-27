/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import NumberFields_Keune_2023.Ch4.Example_4_116_Reduced
public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

noncomputable section

namespace RealQuadratic

def negInvConj (x : ℝ) : ℝ := -1 / conj x

namespace Reduced

variable {D : ℤ}

end Reduced

end RealQuadratic
