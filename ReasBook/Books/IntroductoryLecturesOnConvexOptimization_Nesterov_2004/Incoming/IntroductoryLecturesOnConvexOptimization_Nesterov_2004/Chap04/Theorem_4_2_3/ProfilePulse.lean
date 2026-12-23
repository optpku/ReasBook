/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileTube
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ExcursionApproach
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The actual derivatives generate the initial vertical impulse
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real

variable {x y : ℝ}

theorem on_right_axis (hx : edge-2 ≤ x) :
    radius x 0=x ∧ px x 0=0 ∧ py x 0=0 ∧ pxx x 0=0 ∧ pxy x 0=0 ∧ pyy x 0=base x := by
  have hp := pos_x hx
  have hr : radius x 0 = x := by
    rw [radius,zero_pow (by norm_num : (2:ℕ) ≠ 0),add_zero,Real.sqrt_sq hp.le]
  unfold px py pxx pxy pyy
  rw [outer_gr hx,outer_rk hx,hr,base]
  refine ⟨rfl,?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

theorem axis_field (hx : edge-2 ≤ x) :
    (field x 0).gx=dq x ∧ (field x 0).gy=tiny x ∧ (field x 0).xx=ddq x ∧
      (field x 0).xy=dt x ∧ (field x 0).yy=χ x := by
  obtain ⟨_,h₁,h₂,h₃,h₄,h₅⟩ := on_right_axis hx
  simp [field,smooth,ds,dds,oscillation,do₁,do₂,h₁,h₂,h₃,h₄,h₅,χ]

theorem approach : Approach field D h where
  tiny := hval
  axis x hx := by
    have hl : edge-2 ≤ x := by linarith only [size.long,hx,size.half]
    obtain ⟨hu,hv,ha,hb,hc⟩ := axis_field hl
    obtain ⟨h₁,h₂,_⟩ := tiny_zero
      (show 0.5 ≤ |x-D| by linarith only [hx,le_abs_self (x-D)])
    rw [hu,hv,ha,hb,hc,h₁,h₂]
    refine ⟨(ddq_bounds x).1,?_,rfl,rfl,?_,(dq_bounds x).2⟩
    · rcases le_total W |x-D| with hw|hw
      · rw [χ,(wide_zero hw).1,add_zero]
        exact (base_pos (pos_x hl)).le
      rw [χ]
      linarith only [(abs_le.mp (inside_base hw)).1,(wide_bounds x).1,hpos,
        show μ=lam-1000*h from rfl]
    linarith only [(dq_bounds x).1,pow_pos hpos 3]

theorem pulse_strength (hx : |x-D| ≤ 1e-6*h) : |tiny x+1001*h^2| ≤ 1e-10*h^2 := by
  have he := pow_le_pow_left₀ (abs_nonneg _) hx 2
  rw [sq_abs] at he
  have ht : 1-p (2*(x-D)) ≤ 1e-15 := by
    linarith only [p_local (2*(x-D)),he,pow_le_pow_left₀ hpos.le hval 2]
  rw [abs_le]
  constructor
  · linarith only [(abs_le.mp (tiny_abs x)).1,sq_nonneg h]
  unfold tiny
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg h),sq_nonneg h]

theorem pulse_range (hx : |x-D| ≤ 1e-6*h) :
    edge-2 ≤ x ∧ D-5 ≤ x ∧ x ≤ D+0.01 := by
  obtain ⟨hl,hu⟩ := abs_le.mp hx
  refine ⟨?_,?_,?_⟩ <;> linarith only [hl,hu,hval,size.half,size.long]

theorem pulse_first (hx : |x-D| ≤ 1e-20*h) : Kick h (field x 0) := by
  have hx' : |x-D| ≤ 1e-6*h := by linarith only [hx,hpos]
  obtain ⟨hi,hl,hu⟩ := pulse_range hx'
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := axis_field hi
  refine ⟨hpos,x_raw hi 0,?_,?_,?_,?_⟩
  · rw [h₁]
    linarith only [dq_bound x,mul_le_mul_of_nonneg_right hval (sq_nonneg h),sq_nonneg h]
  · rw [h₂]
    exact pulse_strength hx'
  · rw [h₄]
    linarith only [dt_abs x,mul_le_mul_of_nonneg_right hval hpos.le,hpos]
  rw [h₅]
  linarith only [center_bound hl hu,hpos]

theorem pulse_x (hx : |x-D| ≤ 1e-6*h) (hy : |y| ≤ 2*h) :
    |(field x y).gx| ≤ 1e27*h^3 := by
  have hi := (pulse_range hx).1
  have ho := (inside (show |x-D| ≤ W by linarith only [hx,hval,long])).1
  have hb := size.early ho
  have ht := pow_le_pow_left₀ (base_pos (pos_x hi)).le hb 2
  have hk := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hk
  have hp := hpos
  have hc : |px x y| ≤ h^3 := by
    have hh := mul_le_mul ht hk (sq_nonneg _) (sq_nonneg _)
    linarith only [px_bound hi y,hh,mul_le_mul_of_nonneg_right hval (pow_pos hp 3).le,pow_pos hp 3]
  have hd : |dt x*oscillation y| ≤ 2e16*h^3 := by
    rw [abs_mul]
    apply le_trans (mul_le_mul (dt_abs x) (oscillation_abs y) (abs_nonneg _) (by positivity))
    unfold b
    linarith only [pow_pos hpos 3]
  dsimp [field]
  linarith only [abs_add_le (px x y) (dq x),abs_add_le (px x y+dq x) (dw x*smooth y),
    abs_add_le (px x y+dq x+dw x*smooth y) (dt x*oscillation y),
    hc,dq_bound x,soft_x x y,hd,pow_pos hpos 3]

theorem pulse_y (hx : |x-D| ≤ 1e-6*h)
    (h₁ : 0.99999999*h ≤ y) (h₂ : y ≤ 1.00000001*h) :
    -0.525*h^2 ≤ (field x y).gy ∧ (field x y).gy ≤ -0.515*h^2 := by
  have hp := hpos
  have hy : 0 ≤ y := by linarith only [h₁,hp]
  obtain ⟨hi,hl,hu⟩ := pulse_range hx
  have hc := center_bound hl hu
  have ht := pulse_strength hx
  have hg := soft_gy hi y
  rw [abs_of_nonneg hy] at hg
  have hd : |do₁ y-1| ≤ 2e-12 := by
    apply (cos_est _).trans
    rw [abs_div,abs_of_pos bpos,abs_of_nonneg hy]
    apply (div_le_iff₀ bpos).mpr
    unfold b
    linarith only [h₂,hp]
  have hj : |tiny x * (do₁ y-1)| ≤ 1001*h^2 * 2e-12 := by
    rw [abs_mul]
    exact mul_le_mul (tiny_abs x) hd (abs_nonneg _) (by positivity)
  have hq := pow_le_pow_left₀ (show 0 ≤ 0.99999999*h by positivity) h₁ 2
  have hr := pow_le_pow_left₀ hy h₂ 2
  constructor <;> linarith only [hq,hr,(abs_le.mp ht).1,(abs_le.mp ht).2,
    (abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp hg).1,(abs_le.mp hg).2,
    mul_le_mul_of_nonneg_right (abs_le.mp hc).1 hy,
    mul_le_mul_of_nonneg_right (abs_le.mp hc).2 hy,
    mul_le_mul_of_nonneg_left h₁ hp.le,mul_le_mul_of_nonneg_left h₂ hp.le,sq_pos_of_pos hp]

theorem pulse : Pulse field D h where
  start _ := pulse_first
  finish x y hx h₁ h₂ := by
    refine ⟨pulse_x hx ?_,pulse_y hx h₁ h₂⟩
    rw [abs_le]
    constructor <;> linarith only [h₁,h₂,hpos]

end Profile

end AcceleratedCubic.Excursion
