/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileCurvature
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileWaves
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Pointwise derivative estimates in the strip
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x y v : ℝ}

theorem wide_cost (x y : ℝ) : |ddw x*smooth y| ≤ 0.01*ddq x := by
  rcases le_total W |x-D| with hx|hx
  · rw [(wide_zero hx).2.2,zero_mul,abs_zero]
    linarith only [(ddq_bounds x).1]
  have ht := ddq_soft hx
  unfold W at ht
  linarith only [ht,soft_xx x y,pow_pos hpos 3]

theorem tiny_cost (x y : ℝ) : |ddt x*oscillation y| ≤ 0.01*ddq x := by
  rcases le_total 0.5 |x-D| with hx|hx
  · rw [(tiny_zero hx).2.2,zero_mul,abs_zero]
    linarith only [(ddq_bounds x).1]
  linarith only [ddq_sharp hx,pulse_xx x y,pow_pos hpos 3]

theorem positive_x (x y : ℝ) : pxx x y+0.98*ddq x ≤ (field x y).xx := by
  dsimp [field]
  linarith only [(abs_le.mp (wide_cost x y)).1,(abs_le.mp (tiny_cost x y)).1]

theorem x_raw (hx : edge-2 ≤ x) (y : ℝ) : 0 ≤ (field x y).xx := by
  linarith only [positive_x x y,pxx_nonneg hx y,(ddq_bounds x).1]

theorem drift (hx : edge-2 ≤ x) (hl : x ≤ D-0.5) (y : ℝ) :
    1.5*|(field x y).gx| ≤ 1e28*h^3+0.75*(base x)^2*y^2/1e20 := by
  have ht := tiny_zero (show 0.5 ≤ |x-D| by linarith only [hl,neg_le_abs (x-D)])
  dsimp [field]
  rw [ht.2.1,zero_mul,add_zero]
  linarith only [abs_add_le (px x y+dq x) (dw x*smooth y),abs_add_le (px x y) (dq x),
    px_bound hx y,dq_bound x,soft_x x y,pow_pos hpos 3]

theorem soft_gy (hx : edge-2 ≤ x) (y : ℝ) :
    |(field x y).gy-χ x*y-0.48*|y| *y-tiny x*do₁ y| ≤ 2e-14*y^2 := by
  have hi := py_bound hx y
  have hj := wide_gradient x y
  dsimp [field,χ]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hj).1,
    (abs_le.mp hj).2,sq_nonneg y]

theorem soft_yy (hx : edge-2 ≤ x) (y : ℝ) :
    |(field x y).yy-χ x-0.96*|y|-tiny x*do₂ y| ≤ 2e-14*|y| := by
  have hi := pyy_bound hx y
  have hj := wide_curvature x y
  dsimp [field,χ]
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hi).1,(abs_le.mp hi).2,(abs_le.mp hj).1,
    (abs_le.mp hj).2,abs_nonneg y]

theorem soft_xy_y (hx : edge-2 ≤ x) (y : ℝ) :
    |(field x y).xy-dt x*do₁ y| ≤ 1e-14*|y| := by
  dsimp [field]
  rw [add_sub_cancel_right]
  linarith only [abs_add_le (pxy x y) (dw x*ds y),cross_bound hx y,soft_xy x y,
    mul_le_mul_of_nonneg_right (kappa_bound hx) (abs_nonneg y),
    mul_le_mul_of_nonneg_right hval (abs_nonneg y),abs_nonneg y]

theorem tube (hx : edge-2 ≤ x) (hl : x ≤ D-0.5) (hv : 0.8*h ≤ v)
    (hy : |y| ≤ 3*v) : (field x y).Tube (χ x) y v := by
  obtain ⟨ht,hd,_⟩ := tiny_zero (show 0.5 ≤ |x-D| by linarith only [hl,neg_le_abs (x-D)])
  have hg := soft_gy hx y
  have hh := soft_yy hx y
  have hj := soft_xy_y hx y
  rw [ht,zero_mul,sub_zero] at hg hh
  rw [hd,zero_mul,sub_zero] at hj
  have hs := pow_le_pow_left₀ (abs_nonneg _) hy 2
  rw [sq_abs] at hs
  refine ⟨x_raw hx y,?_,?_,?_,?_⟩
  · have hi := kappa_bound hx
    linarith only [drift hx hl y,mul_le_mul_of_nonneg_right hi (sq_nonneg y),
      hs,mul_le_mul_of_nonneg_right hval (sq_nonneg h),
      pow_le_pow_left₀ (show 0 ≤ 0.8*h by linarith only [hpos]) hv 2,sq_nonneg v]
  · linarith only [hg,hs,sq_nonneg v]
  · linarith only [hj,hy,abs_nonneg y]
  linarith only [hh,hy,abs_nonneg y]

theorem strip : Strip field χ D h where
  size := size
  bounds _ := soft_right
  exact _ _ := plain
  monotone _ _ := soft_mono
  initial x hl hu := by linarith only [(abs_le.mp (center_bound hl hu)).2,hpos]
  flat _ _ := soft_flat
  near _ _ _ hx hl hv _ hy := tube hx hl hv hy
  drift _ y hx hl := drift hx hl y

end Profile

end AcceleratedCubic.Excursion
