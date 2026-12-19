/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Normalizing the initial and terminal masses
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

theorem mass_limit {k : ℕ → ℕ} {a : ℕ → ℝ} {c : ℝ}
    (h₁ : Tendsto (fun n => (k n:ℝ)/a n) atTop (𝓝 c))
    (h₂ : Tendsto (fun n => (a n)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun n => mass (k n)/(a n)^3) atTop (𝓝 (c^3/6)) := by
  have h := ((h₁.mul (h₁.add h₂)).mul (h₁.add (h₂.const_mul 2))).div_const 6
  rw [show c*(c+0)*(c+2*0)/6=c^3/6 by ring] at h
  apply h.congr'
  filter_upwards with n
  unfold mass
  ring

theorem normalized_K :
    Tendsto (fun n => mass (K n)/(size n^2)^3) atTop (𝓝 (1/6)) := by
  rw [show (1:ℝ)/6=1^3/6 by norm_num]
  refine mass_limit (c:=1) ?_ (size_power (by decide))
  exact tendsto_nhds_of_eventually_eq (Eventually.of_forall fun n => by
    rw [K_eq,div_self (pow_ne_zero _ (size_pos n).ne')])

theorem normalized_M :
    Tendsto (fun n => mass (M n)/(size n^3)^3) atTop (𝓝 ((3*scale)^3/6)) := by
  refine mass_limit ?_ (size_power (by decide))
  apply (gamma_limit.const_mul 3).congr'
  filter_upwards with n
  rw [M_eq,gamma,mul_div_assoc]

def fraction (n : ℕ) := mass (K n)/mass (M n)
def xi (n : ℕ) := (mass (K n)-1)/(mass (M n)-1)

theorem fraction_limit :
    Tendsto (fun n => size n * fraction n) atTop (𝓝 0) := by
  have hh := ((normalized_K.div normalized_M
    (by have := scale_pos; positivity)).mul (size_power (by decide : 2 ≠ 0)))
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  have hs := size_pos n
  have hm := mass_pos (M_pos n)
  unfold fraction
  rw [Pi.div_apply]
  field_simp

theorem fraction_small : Tendsto fraction atTop (𝓝 0) := by
  have hh := fraction_limit.mul size_inv
  rw [mul_zero] at hh
  apply hh.congr'
  filter_upwards with n
  rw [mul_comm (size n),mul_assoc,mul_inv_cancel₀ (size_pos n).ne',mul_one]

theorem xi_bounds (n : ℕ) : 0 < xi n ∧ xi n ≤ fraction n ∧ fraction n < 1 := by
  have hh := mass_mono (K_M n)
  have ha := K_mass n
  have hb := M_mass n
  have hm := mass_pos (M_pos n)
  unfold xi fraction
  refine ⟨div_pos (by linarith) (by linarith),?_,(div_lt_one hm).mpr hh⟩
  rw [div_le_div_iff₀ (by linarith) hm]
  linarith only [hh]

theorem xi_limit : Tendsto xi atTop (𝓝 0) :=
  squeeze_zero (fun n => (xi_bounds n).1.le) (fun n => (xi_bounds n).2.1) fraction_small

def Q (n : ℕ) := drop*(mass (K n)-1)/(3*J n^2)

theorem Q_limit : Tendsto Q atTop (𝓝 (9/4)) := by
  have hh := (((normalized_K.sub (size_power (by decide : 6 ≠ 0))).const_mul drop).mul
    (over_J.pow 2)).div_const 3
  have he : drop*(1/6-0)*(scale⁻¹)^2/3=9/4 := by
    rw [inv_pow,scale_sq]
    have := drop_pos
    field_simp
    ring
  rw [he] at hh
  apply hh.congr'
  filter_upwards with n
  have hs := size_pos n
  have hj := J_pos n
  unfold Q
  field_simp

end History

end Profile

end AcceleratedCubic.Excursion
