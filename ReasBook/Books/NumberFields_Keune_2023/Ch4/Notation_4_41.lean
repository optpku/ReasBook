/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_39
public import Mathlib.GroupTheory.GroupAction.Defs

@[expose] public section

noncomputable section

namespace Complex

def IsEquivalent (z₁ z₂ : ℂ) : Prop := ∃ A : GL (Fin 2) ℤ, moebius A z₁ = z₂

end Complex
