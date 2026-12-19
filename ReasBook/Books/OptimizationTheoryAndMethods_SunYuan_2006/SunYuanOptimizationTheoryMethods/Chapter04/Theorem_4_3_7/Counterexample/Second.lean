/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter04.Theorem_4_3_7.Counterexample.First

/-! # The second exact search and propagation to the next restart -/

noncomputable section

namespace TwoStepRestart

variable {p t z m s v w a q : ℝ}

theorem den_second {b : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1/10) (hb : |b| ≤ 1/100) :
    9/10 ≤ 1+2*v^2+b*(1-v)^2 ∧ 1+2*v^2+b*(1-v)^2 ≤ 11/10 := by
  have hs : v^2 ≤ 1/100 := by nlinarith
  have hh : (1-v)^2 ≤ 1 := by nlinarith
  obtain ⟨h₁,h₂⟩ := abs_le.mp hb
  constructor <;> linarith only [hs, hh, sq_nonneg v,
    mul_le_mul_of_nonneg_right h₁ (sq_nonneg (1-v)),
    mul_le_mul_of_nonneg_right h₂ (sq_nonneg (1-v))]

/-- A full block reduces the leading gradient component to the order of
`p² t`. The positive lower bound is needed at the intervening indices. -/
theorem second (h : First p t z m s v)
    (hw : w = m + a*(v-1))
    (hx : q = -t*p*s+a*(2*v+slope m w*(v-1)))
    (hy : q*v = p*s+a*(-1+slope m w*(v-1))) :
    Range q v ∧ p^2*t/100000 ≤ q ∧ q ≤ p^2*t := by
  have hp := h.pos
  have ht := h.tpos
  have hs := h.spos
  have hv := h.vpos
  have ht' := h.upper
  have hv' := h.vle
  have hp' := h.small.trans ht'
  have htv : 1+t*v ≤ 11/10 := by nlinarith
  have hd := den_second hv.le hv' (slope_le m w)
  have hd' : 0 < 1+2*v^2+slope m w*(1-v)^2 := by linarith only [hd.1]
  have he : a*(1+2*v^2+slope m w*(1-v)^2) = p*s*(1+t*v) := by
    linear_combination -v*hx + hy
  have ha : p*s/2 ≤ a := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [he, mul_le_mul_of_nonneg_left hd.2 (mul_pos hp hs).le,
      mul_pos hp hs, show 0 ≤ p*s*t*v by positivity]
  have hb : a ≤ 2*p*s := by
    apply le_of_mul_le_mul_right _ hd'
    linarith only [he, mul_le_mul_of_nonneg_left hd.1 (mul_pos hp hs).le,
      mul_le_mul_of_nonneg_left htv (mul_pos hp hs).le, mul_pos hp hs]
  have ha' : 0 < a := lt_of_lt_of_le (by positivity) ha
  have hstep : 0 ≤ a*(1-v) := mul_nonneg ha'.le (by linarith)
  have hsep : p/3 ≤ z-w := by linarith only [hw, h.dz, hstep]
  have hw' : |w| ≤ 3*p := by
    have hs' := h.sle.trans ht'
    rw [abs_le]
    obtain ⟨h₁,h₂⟩ := abs_le.mp h.hm
    constructor <;> linarith only [hw, h₁, h₂, hp, hb, hstep, mul_pos ha' hv,
      mul_le_mul_of_nonneg_left hs' hp.le]
  have hgap := slope_gap hp hp' h.hz h.hm hw' hsep
  have hg : 0 ≤ slope z m - slope m w := (show 0 ≤ p/5000 by positivity).trans hgap.1
  have heq : q*(1+t*v) = a*(slope z m-slope m w)*(1+t)*(1-v) := by
    linear_combination hx + t*hy + a*h.conj
  have hpos : 0 < 1+t*v := by positivity
  have hlo : p^2*t/100000 ≤ q := by
    apply le_of_mul_le_mul_right _ hpos
    rw [heq]
    have hl : 1/2 ≤ 1-v := by linarith
    have h₁ : 1 ≤ 1+t := by linarith
    calc
      _ ≤ p^2*t/100000 * 2 := by gcongr; linarith
      _ = p*(2/5*t)/2 * (p/5000) * 1 * (1/2) := by ring
      _ ≤ p*s/2 * (p/5000) * 1 * (1/2) := by gcongr; exact h.slo
      _ ≤ _ := by gcongr; exact hgap.1
  have hhi : q ≤ p^2*t := by
    apply le_of_mul_le_mul_right _ hpos
    rw [heq]
    have h₁ : 1+t ≤ 2 := by linarith
    have h₂ : 1-v ≤ 1 := by linarith
    calc
      _ ≤ 2*p*s * (p/10) * 2 * 1 := by gcongr <;> linarith
      _ ≤ 2*p*t * (p/10) * 2 * 1 := by gcongr; exact h.sle
      _ ≤ _ := by linarith only [show 0 ≤ p^2*t by positivity, show 0 ≤ p^2*t^2*v by positivity]
  have hqt : q ≤ v := by
    have hp2 : p^2 ≤ 1/3 := by nlinarith
    linarith only [hhi, mul_le_mul_of_nonneg_right hp2 ht.le, h.vlo]
  exact ⟨⟨lt_of_lt_of_le (by positivity) hlo, hqt, hv'⟩, hlo, hhi⟩

end TwoStepRestart
