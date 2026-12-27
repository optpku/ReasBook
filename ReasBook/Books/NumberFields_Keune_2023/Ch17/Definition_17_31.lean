/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Definition_17_25
public import NumberFields_Keune_2023.Ch17.Notation_17_28
public import Mathlib.Analysis.Convex.Function

@[expose] public section

namespace NumberFieldText.Ch17

universe u
open NumberField.Ramification

noncomputable def inverseHerbrandHasBreak (ψ : ℝ → ℝ) (x : ℝ) : Prop :=
  derivWithin ψ (Set.Ici x) x / derivWithin ψ (Set.Iic x) x ≠ 1

end NumberFieldText.Ch17
