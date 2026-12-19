/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-step restarts in the plane

These are the divided differences of the nonlinear part of the gradient.
Its argument is the sum of the two coordinates.
-/

noncomputable section

namespace TwoStepRestart

def bump (z : ℝ) : ℝ := z^2 / (100*(1+z^2))

def slope (z w : ℝ) : ℝ := (z+w)/(100*(1+z^2)*(1+w^2))

theorem secant (z w : ℝ) : bump z - bump w = slope z w * (z - w) := by
  unfold bump slope
  field_simp
  ring

theorem slope_symm (z w : ℝ) : slope z w = slope w z := by
  unfold slope
  rw [add_comm z w]
  ring

theorem slope_le (z w : ℝ) : |slope z w| ≤ 1/100 := by
  unfold slope
  rw [abs_div, abs_of_pos (show 0 < 100*(1+z^2)*(1+w^2) by positivity),
    div_le_iff₀ (by positivity)]
  apply (abs_add_le z w).trans
  have h (u : ℝ) : 2*|u| ≤ 1+u^2 := by
    rw [← sq_abs]
    nlinarith [sq_nonneg (|u|-1)]
  linarith only [h z, h w, sq_nonneg z, sq_nonneg w, mul_nonneg (sq_nonneg z) (sq_nonneg w)]

theorem slope_small {z w p : ℝ} (hp : 0 ≤ p) (hz : |z| ≤ 2*p) (hw : |w| ≤ 2*p) :
    |slope z w| ≤ p/25 := by
  unfold slope
  rw [abs_div, abs_of_pos (show 0 < 100*(1+z^2)*(1+w^2) by positivity),
    div_le_iff₀ (by positivity)]
  have h : 100 ≤ 100*(1+z^2)*(1+w^2) := by
    nlinarith [sq_nonneg z, sq_nonneg w, mul_nonneg (sq_nonneg z) (sq_nonneg w)]
  linarith only [abs_add_le z w, hz, hw,
    mul_le_mul_of_nonneg_left h (show 0 ≤ p/25 by positivity)]

theorem slope_gap {z m w p : ℝ} (hp : 0 < p) (hs : p ≤ 1/10)
    (hz : |z| ≤ 2*p) (hm : |m| ≤ 2*p) (hw : |w| ≤ 3*p)
    (hsep : p/3 ≤ z-w) :
    p/5000 ≤ slope z m - slope m w ∧ slope z m - slope m w ≤ p/10 := by
  constructor
  · have he : slope z m - slope m w =
        ((z-w)*(1-z*w-m*(z+w)))/(100*(1+z^2)*(1+m^2)*(1+w^2)) := by
      unfold slope
      field_simp
      ring
    have hb {x : ℝ} (hx : |x| ≤ 3*p) : 1+x^2 ≤ 2 := by
      have ha : |x| ≤ 3/10 := by linarith
      rw [← sq_abs]
      nlinarith [abs_nonneg x]
    have hmul {x y : ℝ} (hx : |x| ≤ 3*p) (hy : |y| ≤ 3*p) : x*y ≤ 9/100 := by
      calc
        _ ≤ |x*y| := le_abs_self _
        _ = |x| * |y| := abs_mul _ _
        _ ≤ (3/10:ℝ)*(3/10) := by gcongr <;> linarith
        _ = _ := by norm_num
    have hz' : |z| ≤ 3*p := by linarith
    have hm' : |m| ≤ 3*p := by linarith
    have hmid : 1/2 ≤ 1-z*w-m*(z+w) := by
      linarith only [hmul hz' hw, hmul hm' hz', hmul hm' hw]
    rw [he, le_div_iff₀ (by positivity)]
    calc
      _ ≤ p/5000 * (100 * 2 * 2 * 2) := by gcongr <;> apply hb <;> assumption
      _ ≤ p/3 * (1/2) := by linarith
      _ ≤ _ := by gcongr; linarith
  · have hu := slope_small (p := 3*p/2) (by positivity)
      (z := m) (w := w) (by linarith) (by linarith)
    linarith only [(abs_le.mp (slope_small hp.le hz hm)).2, (abs_le.mp hu).1]

/-- At the start of a block `p` is the first gradient component and `t`
is the ratio of the second component to the first. -/
structure Range (p t : ℝ) : Prop where
  pos : 0 < p
  small : p ≤ t
  upper : t ≤ 1/10

theorem Range.tpos {p t : ℝ} (h : Range p t) : 0 < t := h.pos.trans_le h.small

theorem Range.coord {p t z : ℝ} (h : Range p t) (he : 2*z+3*bump z = p + 2*p*t) :
    0 < z ∧ z ≤ p := by
  have h0 := h.pos
  have h1 := h.tpos
  have hb : bump z = slope z 0*z := by simpa [show bump 0 = 0 by simp [bump]] using secant z 0
  rw [hb] at he
  have hlo : 1 ≤ 2+3*slope z 0 := by linarith [(abs_le.mp (slope_le z 0)).1]
  have hm : 3/2 ≤ 2+3*slope z 0 := by linarith [(abs_le.mp (slope_le z 0)).1]
  have hz : 0 < z := by
    by_contra! hn
    linarith [mul_nonpos_of_nonneg_of_nonpos (zero_le_one.trans hlo) hn, mul_pos h0 h1]
  refine ⟨hz, ?_⟩
  linarith only [mul_le_mul_of_nonneg_right hm hz.le, he, mul_le_mul_of_nonneg_left h.upper h0.le,
    h0]

end TwoStepRestart
