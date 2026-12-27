/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_145_Reduced
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

noncomputable section

namespace RealQuadratic

def IsOrderUnit (m : ℕ) (ν : ℝ) : Prop :=
  ∃ x y : ℤ,
    ν = ((x : ℝ) + (y : ℝ) * Real.sqrt (fieldDisc m : ℝ)) / 2 ∧
      (x ^ 2 - fieldDisc m * y ^ 2 = 4 ∨ x ^ 2 - fieldDisc m * y ^ 2 = -4)

@[mk_iff]
structure IsFundamentalUnit (m : ℕ) (ε : ℝ) : Prop where

  isOrderUnit : IsOrderUnit m ε

  one_lt : 1 < ε

  le_of_one_lt : ∀ ν : ℝ, IsOrderUnit m ν → 1 < ν → ε ≤ ν

def IsFundamentalUnit.ofLeast {m : ℕ} {ε : ℝ} (hunit : IsOrderUnit m ε) (h1 : 1 < ε)
    (hle : ∀ ν : ℝ, IsOrderUnit m ν → 1 < ν → ε ≤ ν) : IsFundamentalUnit m ε :=
  ⟨hunit, h1, hle⟩

end RealQuadratic
