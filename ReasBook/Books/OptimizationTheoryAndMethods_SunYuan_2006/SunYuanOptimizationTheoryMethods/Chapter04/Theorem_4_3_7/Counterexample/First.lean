/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.Secant

/-! # Bounds after one exact negative-gradient step -/

noncomputable section

namespace TwoStepRestart

variable {p t z m s a v : ℝ}

/-- `s` is the second component of the new gradient divided by `p`.
The conjugate direction is a positive multiple of `(v,-1)`. -/
structure First (p t z m s v : ℝ) : Prop extends Range p t where
  hz : |z| ≤ 2*p
  hm : |m| ≤ 2*p
  dz : p/3 ≤ z-m
  slo : 2/5*t ≤ s
  shi : s ≤ 3/5*t
  vlo : t/3 ≤ v
  vhi : v ≤ 2/3*t
  ratio : v*(1+s*t) = t-s
  conj : 2*v-t = slope z m*(1+t)*(1-v)

namespace First

theorem spos (h : First p t z m s v) : 0 < s := by linarith [h.slo, h.tpos]
theorem vpos (h : First p t z m s v) : 0 < v := by linarith [h.vlo, h.tpos]
theorem sle (h : First p t z m s v) : s ≤ t := by linarith [h.shi, h.tpos]
theorem vle (h : First p t z m s v) : v ≤ 1/10 := by linarith [h.vhi, h.upper]

end First

theorem den_bounds {b : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1/10) (hb : |b| ≤ 1/100) :
    19/10 ≤ 2+t^2+b*(1+t)^2 ∧ 2+t^2+b*(1+t)^2 ≤ 21/10 := by
  have hs : t^2 ≤ 1/100 := by nlinarith
  have hh : (1+t)^2 ≤ 2 := by nlinarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  constructor <;> linarith only [hs, hh, sq_nonneg t,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1+t)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (1+t))]

theorem first (h : Range p t) (hstart : 2*z+3*bump z = p+2*p*t)
    (hm : m = z-a*p*(1+t))
    (ha : a*(2+t^2+slope z m*(1+t)^2) = 1+t^2)
    (hs : s = t-a*(t+slope z m*(1+t))) :
    First p t z m s ((t-s)/(1+s*t)) := by
  have hp := h.pos
  have ht := h.tpos
  have ht' := h.upper
  have hd := den_bounds ht.le ht' (slope_le z m)
  have hd' : 0 < 2+t^2+slope z m*(1+t)^2 := by linarith only [hd.1]
  have ha₁ : 1/3 ≤ a := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [ha,hd.2,sq_nonneg t]
  have ha₂ : a ≤ 1 := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [ha,hd.1,show t^2 ≤ 1/100 by nlinarith]
  obtain ⟨hz₁,hz₂⟩ := h.coord hstart
  have hdist : p/3 ≤ z-m := by
    have h1 : 1 ≤ 1+t := by linarith
    rw [hm, sub_sub_cancel]
    calc
      _ = 1/3*p*1 := by ring
      _ ≤ _ := by gcongr
  have hzm : |m| ≤ 2*p := by
    have hstep : a*p*(1+t) ≤ 1*p*(1+1/10) := by gcongr
    rw [abs_le]
    constructor <;> linarith only [hstep, hp, hm, hdist, hz₁, hz₂]
  have hz : |z| ≤ 2*p := by rw [abs_of_pos hz₁]; linarith
  have hs' : s*(2+t^2+slope z m*(1+t)^2) = t-slope z m*(1-t^2) := by
    rw [hs]
    linear_combination -(t+slope z m*(1+t))*ha
  have hsm : |slope z m*(1-t^2)| ≤ t/25 := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ 1-t^2 by nlinarith)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (by nlinarith)).trans
      ((slope_small hp.le hz hzm).trans (by linarith [h.small]))
  have hs₁ : 2/5*t ≤ s := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [hs', (abs_le.mp hsm).2, mul_le_mul_of_nonneg_left hd.2 ht.le, ht]
  have hs₂ : s ≤ 3/5*t := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [hs', (abs_le.mp hsm).1, mul_le_mul_of_nonneg_left hd.1 ht.le, ht]
  have hsp : 0 < s := by linarith
  have hv : 0 < 1+s*t := by positivity
  have hv' : s*t ≤ 1/10 := by nlinarith
  refine ⟨h,hz,hzm,hdist,hs₁,hs₂,?_,?_,div_mul_cancel₀ _ hv.ne',?_⟩
  · apply (le_div_iff₀ hv).mpr
    linarith only [hs₂, ht, mul_le_mul_of_nonneg_left hv' ht.le]
  · apply (div_le_iff₀ hv).mpr
    linarith only [hs₁, ht, show 0 ≤ s*t^2 by positivity]
  · field_simp
    linear_combination -hs'

end TwoStepRestart
