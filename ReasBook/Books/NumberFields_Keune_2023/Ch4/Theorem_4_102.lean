/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Digits
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction
public import NumberFields_Keune_2023.Ch4.Definition_4_101

/-! # Theorem 4.59 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

theorem isReduced_iff_hasPurelyPeriodicExpansion {γ : ℝ} (hγ : RealQuadratic.IsQuadratic γ) :
    RealQuadratic.IsReduced γ ↔ ContinuedFraction.HasPurelyPeriodicExpansion γ :=
  ⟨RealQuadratic.cf_pure, RealQuadratic.cf_red_of_pure hγ⟩
