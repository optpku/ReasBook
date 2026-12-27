/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import NumberFields_Keune_2023.Ch4.Proposition_4_97_DiscInvariance

/-! # Proposition 4.56 · Keune, *Number Fields* -/

@[expose] public section

noncomputable section

namespace RealQuadratic

theorem disc_gaussMap {γ : ℝ} (h : IsQuadratic γ) : disc (Real.gaussMap γ) = disc γ := by
  have hne : γ - (⌊γ⌋ : ℝ) ≠ 0 := by
    intro hn
    have he : γ = (⌊γ⌋ : ℝ) := sub_eq_zero.mp hn
    change (minpoly ℚ γ).natDegree = 2 at h
    have hf : (⌊γ⌋ : ℝ) = algebraMap ℚ ℝ (⌊γ⌋ : ℚ) := by simp
    rw [he, hf, minpoly.eq_X_sub_C,
      Polynomial.natDegree_X_sub_C] at h
    omega
  rw [Real.gaussMap_eq_inv_sub_floor]
  exact (quadratic_disc_of_unimodular h 0 1 1 (-⌊γ⌋) (by norm_num) (by
    simpa only [Int.cast_neg, Int.cast_zero, Int.cast_one, one_mul, zero_mul, zero_add, sub_eq_add_neg] using
      mul_inv_cancel₀ hne)).2

end RealQuadratic
