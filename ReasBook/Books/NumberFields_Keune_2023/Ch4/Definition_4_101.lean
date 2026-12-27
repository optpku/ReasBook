/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Definition_4_101_Conjugate
public import Mathlib.NumberTheory.Real.GoldenRatio
public import Mathlib.Order.Interval.Set.Defs
public import Mathlib.Tactic.MkIffOfInductiveProp

@[expose] public section

noncomputable section

namespace RealQuadratic

@[mk_iff]
structure IsReduced (γ : ℝ) : Prop where

  isQuadratic : IsQuadratic γ

  one_lt : 1 < γ

  neg_one_lt_conj : -1 < conj γ

  conj_lt_zero : conj γ < 0

def IsReduced.ofInequalities {γ : ℝ} (hq : IsQuadratic γ) (h₁ : 1 < γ) (h₂ : -1 < conj γ)
    (h₃ : conj γ < 0) : IsReduced γ :=
  ⟨hq, h₁, h₂, h₃⟩

end RealQuadratic
