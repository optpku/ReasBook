/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.Algebra.Order.Floor.Ring

@[expose] public section

noncomputable section

namespace RealQuadratic

def IsTypeB (γ : ℝ) : Prop := γ + conj γ = (⌊γ⌋ : ℝ)

end RealQuadratic
