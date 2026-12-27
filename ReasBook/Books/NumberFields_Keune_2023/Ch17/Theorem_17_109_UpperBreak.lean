/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch17.Definition_17_35_UpperNumbering
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Order.Interval.Set.Defs

@[expose] public section

noncomputable section

universe u

namespace NumberField

namespace Ramification

section UpperBreak

variable {G : Type u} [Group G]

def isUpperRamificationBreak (V : ℝ → Subgroup G) (ψ : ℝ → ℝ) (b : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ y ∈ Set.Ioo b (b + ε),
    upperRamificationAt V ψ y < upperRamificationAt V ψ b

end UpperBreak

section Fiber

def herbrandPhiFiber (φ : ℝ → ℝ) (x : ℝ) : Set ℚ :=
  {v : ℚ | φ (v : ℝ) = x}

end Fiber

end Ramification

end NumberField
