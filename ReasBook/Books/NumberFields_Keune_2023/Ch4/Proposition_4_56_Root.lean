/-
Copyright (c) 2026 Yankun Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/
module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Tactic

@[expose] public noncomputable section
namespace NumberField.Quadratic
set_option maxHeartbeats 1800000 in
lemma nf_root
    (D a b c : ℤ) (s z : ℂ)
    (hD : D < 0)
    (hs : s ^ 2 = (D : ℂ))
    (hsi : 0 < s.im)
    (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = D) :
    (z = (s - (b : ℂ)) / (2 * (a : ℂ))) ↔
      (0 < z.im ∧ (a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ) = 0) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hden : 2 * (a : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) haC
  have hdC : (b : ℂ) ^ 2 - 4 * (a : ℂ) * (c : ℂ) = (D : ℂ) := by
    exact_mod_cast hd
  have hcomplete :
      (2 * (a : ℂ) * z + (b : ℂ)) ^ 2 - s ^ 2 =
        4 * (a : ℂ) * ((a : ℂ) * z ^ 2 + (b : ℂ) * z + (c : ℂ)) := by
    linear_combination hdC - hs
  rw [eq_div_iff hden, mul_comm z, eq_sub_iff_add_eq]
  constructor
  · intro he
    have him : 2 * (a : ℝ) * z.im = s.im := by
      simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im he
    constructor
    · by_contra! hn
      have hp := mul_nonpos_of_nonneg_of_nonpos
        (show 0 ≤ 2 * (a : ℝ) by positivity) hn
      linarith
    · have hn : 4 * (a : ℂ) ≠ 0 := by
        exact mul_ne_zero (by norm_num) haC
      apply mul_left_cancel₀ hn
      rw [mul_zero, ← hcomplete, he, sub_self]
  · rintro ⟨hzi, hq⟩
    have hsq : (2 * (a : ℂ) * z + (b : ℂ)) ^ 2 = s ^ 2 := by
      apply sub_eq_zero.mp
      rw [hcomplete, hq, mul_zero]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hp | hn
    · exact hp
    · have him : 2 * (a : ℝ) * z.im = -s.im := by
        simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im hn
      have hp : 0 < 2 * (a : ℝ) * z.im := by positivity
      linarith

set_option maxHeartbeats 1800000 in
lemma nf_bounds
    (D a b c : ℤ) (s z : ℂ)
    (hD : D < 0)
    (hs : s ^ 2 = (D : ℂ))
    (hsi : 0 < s.im)
    (ha : 0 < a)
    (hd : b ^ 2 - 4 * a * c = D)
    (hz : z = (s - (b : ℂ)) / (2 * (a : ℂ))) :
    (-a ≤ b ∧ b < a ∧ a ≤ c ∧ (0 < b → a < c)) ↔
      (-(1 / 2 : ℝ) < z.re ∧ z.re ≤ 1 / 2 ∧
        1 ≤ ‖z‖ ∧ (z.re < 0 → 1 < ‖z‖)) := by
  have haR : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  have hden : 2 * (a : ℂ) ≠ 0 := by
    exact mul_ne_zero (by norm_num) haC
  have hdR : (b : ℝ) ^ 2 - 4 * (a : ℝ) * (c : ℝ) = (D : ℝ) := by
    exact_mod_cast hd
  -- The imaginary part of s² vanishes.
  have hsim : s.re * s.im + s.im * s.re = 0 := by
    simpa [pow_two, Complex.mul_im] using congrArg Complex.im hs
  have hsr : s.re = 0 := by
    have hp : s.re * s.im = 0 := by linarith
    exact (mul_eq_zero.mp hp).resolve_right hsi.ne'
  -- The real part of s² determines s.im².
  have hsre : -(s.im * s.im) = (D : ℝ) := by
    simpa [pow_two, Complex.mul_re, hsr] using congrArg Complex.re hs
  -- Clear the denominator before taking real and imaginary parts.
  have he : 2 * (a : ℂ) * z = s - (b : ℂ) := by
    rw [mul_comm]
    exact (eq_div_iff hden).mp hz
  have hre : 2 * (a : ℝ) * z.re = -(b : ℝ) := by
    simpa [Complex.mul_re, Complex.mul_im, hsr] using congrArg Complex.re he
  have him : 2 * (a : ℝ) * z.im = s.im := by
    simpa [Complex.mul_re, Complex.mul_im] using congrArg Complex.im he
  -- The norm identity, in denominator-free form.
  have hnorm : (a : ℝ) * ‖z‖ ^ 2 = (c : ℝ) := by
    have hre2 : (2 * (a : ℝ) * z.re) ^ 2 = (-(b : ℝ)) ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) hre
    have him2 : (2 * (a : ℝ) * z.im) ^ 2 = s.im ^ 2 :=
      congrArg (fun x : ℝ => x ^ 2) him
    rw [Complex.sq_norm, Complex.normSq_apply]
    apply mul_left_cancel₀ (show 4 * (a : ℝ) ≠ 0 by positivity)
    linear_combination hre2 + him2 + hdR - hsre
  -- Translate the three conditions involving b.
  have hb_lower : -(a : ℝ) ≤ (b : ℝ) ↔ z.re ≤ 1 / 2 := by
    conv_rhs => rw [← mul_le_mul_iff_right₀ haR]
    constructor <;> intro h <;> linarith only [hre, h]
  have hb_upper : (b : ℝ) < (a : ℝ) ↔ -(1 / 2 : ℝ) < z.re := by
    conv_rhs => rw [← mul_lt_mul_iff_right₀ haR]
    constructor <;> intro h <;> linarith only [hre, h]
  have hb_pos : (0 : ℝ) < (b : ℝ) ↔ z.re < 0 := by
    constructor
    · intro h
      by_contra! hn
      have hp := mul_nonneg haR.le hn
      nlinarith
    · intro h
      have hn := mul_neg_of_pos_of_neg haR h
      nlinarith
  -- Translate the weak and strict norm conditions.
  have hc_le : (a : ℝ) ≤ (c : ℝ) ↔ 1 ≤ ‖z‖ := by
    have hsq : (a : ℝ) ≤ (c : ℝ) ↔ 1 ≤ ‖z‖ ^ 2 := by
      rw [← hnorm]
      simpa only [mul_one] using (mul_le_mul_iff_right₀ haR (b := (1 : ℝ)) (c := ‖z‖ ^ 2))
    rw [hsq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  have hc_lt : (a : ℝ) < (c : ℝ) ↔ 1 < ‖z‖ := by
    have hsq : (a : ℝ) < (c : ℝ) ↔ 1 < ‖z‖ ^ 2 := by
      rw [← hnorm]
      simpa only [mul_one] using (mul_lt_mul_iff_right₀ haR (b := (1 : ℝ)) (c := ‖z‖ ^ 2))
    rw [hsq]
    constructor <;> intro h <;> nlinarith [norm_nonneg z]
  -- Cast the integer conditions and reorder the first two conjuncts.
  have hcast :
      (-a ≤ b ∧ b < a ∧ a ≤ c ∧ (0 < b → a < c)) ↔
        (-(a : ℝ) ≤ (b : ℝ) ∧ (b : ℝ) < (a : ℝ) ∧
          (a : ℝ) ≤ (c : ℝ) ∧ ((0 : ℝ) < (b : ℝ) → (a : ℝ) < (c : ℝ))) := by
    norm_cast
  rw [hcast, hb_lower, hb_upper, hc_le, hb_pos, hc_lt]
  tauto
end NumberField.Quadratic
