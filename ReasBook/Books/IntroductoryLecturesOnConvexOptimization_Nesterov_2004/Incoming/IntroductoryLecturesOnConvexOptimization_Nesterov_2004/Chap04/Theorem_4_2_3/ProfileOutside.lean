/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derivative estimates for the radial term on the outer half plane
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real

variable {x y : ℝ}

theorem rsq (x y : ℝ) : (radius x y)^2 = x^2+y^2 :=
  Real.sq_sqrt (by positivity)

theorem x_le (x y : ℝ) : |x| ≤ radius x y := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg y]

theorem y_le (x y : ℝ) : |y| ≤ radius x y := by
  apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
  rw [sq_abs,Real.sq_sqrt (by positivity)]
  linarith only [sq_nonneg x]

theorem rad_top (x y : ℝ) : radius x y ≤ |x|+|y| := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [rsq x y,sq_abs x,sq_abs y,mul_nonneg (abs_nonneg x) (abs_nonneg y)]

theorem pos_x (hx : edge-2 ≤ x) : 0 < x := by linarith only [hx,edge_wide]

theorem outer (hx : edge-2 ≤ x) (y : ℝ) :
    R < radius x y ∧ x ≤ radius x y := by
  have ht := (le_abs_self x).trans (x_le x y)
  unfold R
  exact ⟨by linarith only [hx,ht,edge_wide],ht⟩

theorem outer_gr (hx : edge-2 ≤ x) (y : ℝ) :
    capGrad (radius x y) = 1/radius x y :=
  if_neg (outer hx y).1.not_ge

theorem outer_rk (hx : edge-2 ≤ x) (y : ℝ) :
    capRank (radius x y) = 1/(radius x y)^3 :=
  if_neg (outer hx y).1.not_ge

theorem kappa_bound (hx : edge-2 ≤ x) :
    (base x)^2/1e20 ≤ 4e-16 := by
  linarith only [pow_le_pow_left₀ (base_pos (pos_x hx)).le (base_le hx) 2,
    (show (197:ℝ)^2/1e20 = 3.8809e-16 by norm_num)]

theorem px_bound (hx : edge-2 ≤ x) (y : ℝ) :
    |px x y| ≤ 0.5*(base x)^2*y^2/1e20 := by
  have hp := pos_x hx
  have ht := (outer hx y).2
  have hr := lt_of_lt_of_le hp ht
  have hpx : px x y ≤ 0 := by
    rw [px,outer_gr hx,one_div,inv_mul_eq_div]
    exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) (sub_nonpos.mpr ((div_le_one hr).mpr ht))
  rw [abs_of_nonpos hpx,px,outer_gr hx,base]
  field_simp
  have hh := congrArg (· * radius x y) (rsq x y)
  linarith only [hh,mul_nonneg (sq_nonneg (radius x y-x))
    (show 0 ≤ radius x y+2*x by positivity)]

theorem cross_bound (hx : edge-2 ≤ x) (y : ℝ) :
    |pxy x y| ≤ (base x)^2/1e20*|y| := by
  have hp := pos_x hx
  have ht := (outer hx y).2
  have hr := lt_of_lt_of_le hp ht
  rw [pxy,outer_rk hx,abs_mul,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ)<1e20 by norm_num),
    abs_of_pos (show 0 < 1/radius x y^3 by positivity),abs_of_pos hp]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg y)
  unfold base
  field_simp
  linarith only [pow_le_pow_left₀ hp.le ht 3]

theorem outside_g (hx : edge-2 ≤ x) (y : ℝ) :
    |base (radius x y)-base x| ≤ (base x)^2/1e20*|y| := by
  have hp := pos_x hx
  have ht := (outer hx y).2
  have hr := lt_of_lt_of_le hp ht
  have hk := rad_top x y
  rw [abs_of_pos hp] at hk
  rw [abs_of_nonpos (sub_nonpos.mpr (base_mono hp ht))]
  unfold base
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hk hp.le,mul_le_mul_of_nonneg_right ht (abs_nonneg y)]

theorem py_bound (hx : edge-2 ≤ x) (y : ℝ) :
    |py x y - base x*y| ≤ 4e-16*y^2 := by
  have he : py x y = base (radius x y)*y := by rw [py,base,outer_gr hx]; ring
  rw [he,← sub_mul,abs_mul,← sq_abs,sq,← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((outside_g hx y).trans
    (mul_le_mul_of_nonneg_right (kappa_bound hx) (abs_nonneg y))) (abs_nonneg y)

theorem pyy_bound (hx : edge-2 ≤ x) (y : ℝ) :
    |pyy x y - base x| ≤ 8e-16*|y| := by
  have hp := pos_x hx
  have ht := (outer hx y).2
  have hr := lt_of_lt_of_le hp ht
  have he : pyy x y = base (radius x y) - (1e20*|y| /(radius x y)^3)*|y| := by
    rw [pyy,outer_gr hx,outer_rk hx,base]
    field_simp
    linarith only [sq_abs y]
  have hb : 1e20*|y| /(radius x y)^3 ≤ (base x)^2/1e20 := by
    unfold base
    field_simp
    linarith only [mul_le_mul_of_nonneg_right (y_le x y) (sq_nonneg x),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le ht 2) hr.le]
  have hk := (outside_g hx y).trans
    (mul_le_mul_of_nonneg_right (kappa_bound hx) (abs_nonneg y))
  rw [he,abs_le]
  have hn : 0 ≤ (1e20*|y| /(radius x y)^3)*|y| := by positivity
  constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,hn,abs_nonneg y,
    mul_le_mul_of_nonneg_right (hb.trans (kappa_bound hx)) (abs_nonneg y)]

theorem pxx_nonneg (hx : edge-2 ≤ x) (y : ℝ) : 0 ≤ pxx x y := by
  have hr := lt_of_lt_of_le (pos_x hx) (outer hx y).2
  rw [pxx,outer_gr hx,outer_rk hx]
  field_simp
  linarith only [rsq x y,sq_nonneg y]

end Profile

end AcceleratedCubic.Excursion
