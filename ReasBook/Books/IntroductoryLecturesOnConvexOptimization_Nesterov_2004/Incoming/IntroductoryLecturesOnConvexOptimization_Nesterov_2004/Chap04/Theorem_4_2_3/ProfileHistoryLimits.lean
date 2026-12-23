/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryTune
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Limits that hold for every sequence of allowed slope parameters
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

def Family (r : ℕ → ℝ) : Prop := ∀ n, r n ∈ box

theorem inv_K : Tendsto (fun n => (K n:ℝ)⁻¹) atTop (𝓝 0) := by
  simpa only [K_eq] using (size_power (by decide : 2 ≠ 0))

theorem inv_M : Tendsto (fun n => (M n:ℝ)⁻¹) atTop (𝓝 0) := by
  simpa [M_eq] using J_inv.mul_const ((3:ℝ)⁻¹)

theorem lead_K : Tendsto (fun n => size n/(K n:ℝ)) atTop (𝓝 0) := by
  apply size_inv.congr'
  filter_upwards with n
  have := size_pos n
  rw [K_eq]
  field_simp

theorem lead_M : Tendsto (fun n => size n/(M n:ℝ)) atTop (𝓝 0) := by
  have ht := tiny_ratio.div_const 3
  rw [zero_div] at ht
  apply ht.congr'
  filter_upwards with n
  rw [M_eq]
  ring

theorem times_limit : Tendsto (fun n => ((K n:ℝ)+3)/J n) atTop (𝓝 0) := by
  simpa only [K_eq,add_mul,div_eq_mul_inv,mul_zero,add_zero] using
    small_ratio.add (J_inv.const_mul 3)

namespace Family

variable {r : ℕ → ℝ} (u : Family r)

include u

theorem slope_limit : Tendsto (fun n => slope n (r n)) atTop (𝓝 0) :=
  squeeze_zero (fun n => (slope_bounds n (u n)).1.le)
    (fun n => (slope_bounds n (u n)).2.1) (by simpa using xi_limit.const_mul drop)

theorem sK_limit : Tendsto (fun n => (trial n (r n)).S (K n)) atTop (𝓝 (9/4)) := by
  have h : Tendsto (fun n => (1-r n)*xi n) atTop (𝓝 0) := by
    apply squeeze_zero _ _ xi_limit
    · intro n
      exact mul_nonneg (by linarith only [(u n).2]) (xi_bounds n).1.le
    intro n
    exact mul_le_of_le_one_left (xi_bounds n).1.le (sub_le_self _ (u n).1)
  simpa only [sK,sub_zero,one_mul] using (h.const_sub 1).mul Q_limit

theorem V_limit : Tendsto (fun n => (trial n (r n)).V (K n)) atTop (𝓝 1.5) := by
  have h := u.sK_limit.sqrt
  rw [show √(9/4:ℝ)=1.5 by norm_num] at h
  exact h

theorem dJ_limit :
    Tendsto (fun n => J n * (trial n (r n)).d) atTop (𝓝 (√drop)) := by
  have h := (u.slope_limit.const_sub drop).sqrt
  rw [sub_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (dJ n (u n)).symm)

theorem eJ_limit : Tendsto (fun n => J n * (trial n (r n)).e) atTop (𝓝 0) := by
  have h := u.slope_limit.sqrt
  rw [Real.sqrt_zero] at h
  exact h.congr' (Eventually.of_forall fun n => (eJ n (u n)).symm)

theorem d_limit : Tendsto (fun n => (trial n (r n)).d) atTop (𝓝 0) := by
  have h := u.dJ_limit.mul J_inv
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [mul_comm (J n),mul_assoc,mul_inv_cancel₀ (J_pos n).ne',mul_one]

theorem e_limit : Tendsto (fun n => (trial n (r n)).e) atTop (𝓝 0) := by
  have h := u.eJ_limit.mul J_inv
  rw [mul_zero] at h
  apply h.congr'
  filter_upwards with n
  rw [mul_comm (J n),mul_assoc,mul_inv_cancel₀ (J_pos n).ne',mul_one]

theorem kd_limit : Tendsto (fun n => (K n:ℝ)*(trial n (r n)).d) atTop (𝓝 0) := by
  have h := small_ratio.mul u.dJ_limit
  rw [zero_mul] at h
  apply h.congr'
  filter_upwards with n
  rw [← mul_assoc,div_mul_cancel₀ _ (J_pos n).ne',K_eq]

theorem kd_leading :
    Tendsto (fun n => size n*(K n:ℝ)*(trial n (r n)).d) atTop (𝓝 (scale⁻¹ * √drop)) := by
  apply (over_J.mul u.dJ_limit).congr'
  filter_upwards with n
  rw [← mul_assoc,div_mul_cancel₀ _ (J_pos n).ne',K_eq]
  ring

theorem me_limit : Tendsto (fun n => ((M n:ℝ)+3)*(trial n (r n)).e/4) atTop (𝓝 0) := by
  have h := ((u.eJ_limit.const_mul 3).add (u.e_limit.const_mul 3)).div_const 4
  norm_num at h
  apply h.congr'
  filter_upwards with n
  rw [M_eq]
  ring

end Family

end History

end Profile

end AcceleratedCubic.Excursion
