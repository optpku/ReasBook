/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryCenter
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Opposite signs at the ends of the interval
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

theorem zero_family : Family (fun _ => 0) := fun _ => box_zero

theorem end_family : Family (fun _ => 1/4) := fun _ => box_end

theorem expected_zero (n : ℕ) :
    expected n 0 = 2/3*(trial n 0).V (K n) +
      fraction n*((trial n 0).X (K n)-2/3*(trial n 0).V (K n)) := by
  have h : (trial n 0).V (M n) = 0 := by rw [Trial.V,sM,zero_mul,Real.sqrt_zero]
  rw [expected,avg,h,Trial.mean]
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div,add_zero]
  ring

theorem faster : ∀ᶠ n in atTop,
    fraction n*((trial n 0).X (K n)-2/3*(trial n 0).V (K n))+
    3/(M n:ℝ)*(trial n 0).V (K n)+4/(K n:ℝ)*(trial n 0).V (K n)
    < (K n:ℝ)*(trial n 0).d/4 := by
  have hu := zero_family.V_limit
  have h₁ := fraction_limit.mul (zero_family.left_limit.sub (hu.const_mul (2/3)))
  have h₂ := (lead_M.const_mul 3).mul hu
  have h₃ := (lead_K.const_mul 4).mul hu
  have hh := ((h₁.add h₂).add h₃).eventually_lt (zero_family.kd_leading.div_const 4)
    (by have := scale_pos; have := drop_pos; rw [zero_mul, mul_zero,zero_mul,
      mul_zero,zero_mul,add_zero,add_zero]; positivity)
  filter_upwards [hh] with n hn
  apply (mul_lt_mul_iff_right₀ (size_pos n)).mp
  simp only [div_eq_mul_inv] at hn ⊢
  linarith only [hn]

theorem undershoot : ∀ᶠ n in atTop, (trial n 0).X (M n) < aim n 0 := by
  filter_upwards [faster,zero_family.ordered] with n hn hu
  have hl := (before n box_zero).1
  have hr := (after n box_zero).2
  rw [expected_zero] at hr
  linarith only [hn,hu,hl,hr]

theorem end_momentum :
    Tendsto (fun n => (trial n (1/4)).V (M n)) atTop (𝓝 0.75) := by
  have h := (Q_limit.const_mul (1/4)).sqrt
  rw [show √((1:ℝ)/4*(9/4))=0.75 by norm_num] at h
  simpa only [Trial.V,sM] using h

theorem end_avg : Tendsto (fun n => avg n (1/4)) atTop (𝓝 (7/6)) := by
  have h := (end_family.V_limit.add
    ((end_momentum.pow 2).div (end_family.V_limit.add end_momentum) (by norm_num))).const_mul (2/3)
  rw [show (2:ℝ)/3*(1.5+0.75^2/(1.5+0.75))=7/6 by norm_num] at h
  exact h

theorem end_expected : Tendsto (fun n => expected n (1/4)) atTop (𝓝 (7/6)) := by
  have h := (fraction_small.mul end_family.left_limit).add
    ((fraction_small.const_sub 1).mul end_avg)
  rw [zero_mul,sub_zero,one_mul,zero_add] at h
  exact h

theorem overshoot : ∀ᶠ n in atTop, aim n (1/4) < (trial n (1/4)).X (M n) := by
  have h := end_family.aim_limit.eventually_lt (end_expected.sub end_family.me_limit)
    (by norm_num)
  filter_upwards [h] with n hn
  exact hn.trans_le (after n box_end).1

end History

end Profile

end AcceleratedCubic.Excursion
