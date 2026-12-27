/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Theorem_4_100_Reverse
public import NumberFields_Keune_2023.Ch4.Definition_4_101
public import NumberFields_Keune_2023.Ch4.Example_4_117_Involution
public import NumberFields_Keune_2023.Ch4.Theorem_4_102_ContinuedFraction
public import Mathlib.Algebra.Squarefree.Basic

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem negInvConj_isReduced {γ : ℝ} (hγ : IsReduced γ) : IsReduced (negInvConj γ) :=
  cf_invred hγ

theorem negInvConj_conj_mem_Ioo {γ : ℝ} (hγ : IsReduced γ) :
    conj (negInvConj γ) ∈ Set.Ioo (-1 : ℝ) 0  := by
  obtain ⟨_, _, h₁, h₂⟩ := cf_invred hγ
  exact ⟨h₁, h₂⟩

end RealQuadratic
