/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Notation_4_35
public import NumberFields_Keune_2023.Ch4.Definition_4_105_GaussMap
public import NumberFields_Keune_2023.Ch4.Proposition_4_44

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem disc_add_int {γ : ℝ} (h : IsQuadratic γ) (k : ℤ) : disc (γ + (k : ℝ)) = disc γ := by
  exact (quadratic_disc_of_unimodular h 1 k 0 1 (by norm_num) (by simp)).2

theorem disc_inv {γ : ℝ} (h : IsQuadratic γ) : disc γ⁻¹ = disc γ := by
  have hn : γ ≠ 0 := by
    intro hz
    change (minpoly ℚ γ).natDegree = 2 at h
    simp [hz] at h
  exact (quadratic_disc_of_unimodular h 0 1 1 0 (by norm_num) (by simp [hn])).2

end RealQuadratic
