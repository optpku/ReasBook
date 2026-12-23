/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryLimits
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Center convergence and the separation of the two regions
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

def aim (n : ℕ) (r : ℝ) := (trial n r).center + (gate+3)/J n

theorem inv_offset : Tendsto (fun n => ((K n:ℝ)+3)⁻¹) atTop (𝓝 0) := by
  apply squeeze_zero _ _ inv_K
  · intro n
    positivity
  intro n
  exact (inv_anti₀ (by exact_mod_cast K_pos n : 0 < (K n:ℝ))
    (le_add_of_nonneg_right (by norm_num)))

namespace Family

variable {r : ℕ → ℝ} (u : Family r)

include u

theorem left_limit : Tendsto (fun n => (trial n (r n)).X (K n)) atTop (𝓝 1) := by
  have h₁ := u.V_limit.const_mul (2/3)
  have h₂ := u.kd_limit.div_const 4
  have h₃ := ((inv_K.const_mul 4).mul u.V_limit)
  have hl := (h₁.add h₂).sub h₃
  have hr := h₁.add ((u.kd_limit.add (u.d_limit.const_mul 7)).div_const 4)
  norm_num at hl hr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hr ?_ ?_ <;> intro n
  · simpa only [div_eq_mul_inv] using (before n (u n)).1
  simpa only [add_mul] using (before n (u n)).2

theorem shift :
    Tendsto (fun n => (trial n (r n)).center - (trial n (r n)).X (K n)) atTop (𝓝 0) := by
  have h := (((u.V_limit.sub u.left_limit).const_mul 3).div_const 2).mul inv_offset
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [← tK n (r n),Trial.half_gap]
  field_simp

theorem center_limit : Tendsto (fun n => (trial n (r n)).center) atTop (𝓝 1) := by
  simpa only [sub_add_cancel,zero_add] using u.shift.add u.left_limit

theorem aim_limit : Tendsto (fun n => aim n (r n)) atTop (𝓝 1) := by
  simpa only [aim,div_eq_mul_inv,mul_zero,add_zero] using
    u.center_limit.add (J_inv.const_mul (gate+3))

theorem lower :
    ∀ᶠ n in atTop, (trial n (r n)).X 1 ≤ (trial n (r n)).X (K n) := by
  have h := (u.d_limit.const_mul (√2)).eventually_lt u.left_limit (by norm_num)
  filter_upwards [h] with n hn
  rw [Trial.X_one]
  exact hn.le

theorem gap : ∀ᶠ n in atTop,
    2*R + (gate+3) + J n*(trial n (r n)).e ≤
    J n*((trial n (r n)).center-(trial n (r n)).X (K n)) := by
  have h₁ := ((u.eJ_limit.const_add (2*R+(gate+3))).mul times_limit).const_mul 2
  have h₂ := (u.V_limit.sub u.left_limit).const_mul 3
  have hh := h₁.eventually_lt h₂ (by rw [mul_zero,mul_zero]; norm_num)
  filter_upwards [hh] with n hn
  rw [← tK n (r n),Trial.half_gap]
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  have hj := J_pos n
  rw [← mul_div_assoc,← mul_div_assoc,div_lt_iff₀ hj] at hn
  rw [tK]
  linarith only [hn]

theorem ordered : ∀ᶠ n in atTop, (trial n (r n)).X (K n) ≤ aim n (r n) := by
  filter_upwards [u.gap] with n hn
  have h : 0 ≤ J n*((trial n (r n)).center-(trial n (r n)).X (K n)) :=
    le_trans (by
      have := gate_pos
      have := Rpos
      have := J_pos n
      have := (trial n (r n)).e_pos
      positivity) hn
  exact (sub_nonneg.mp (nonneg_of_mul_nonneg_right h (J_pos n))).trans
    (le_add_of_nonneg_right (by have := gate_pos; have := J_pos n; positivity))

end Family

end History

end Profile

end AcceleratedCubic.Excursion
