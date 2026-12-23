/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileBump
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bounds for the oscillatory factors and their derivatives
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real

variable {x y : ℝ}

theorem cos_est (x : ℝ) : |cos x-1| ≤ |x| := by
  simpa using Real.abs_cos_sub_cos_le x 0

theorem sin_est (x : ℝ) : |sin x-x| ≤ x^2 := by
  rcases le_total |x| 2 with h|h
  · rw [abs_sub_comm]
    have hz := mul_le_mul_of_nonneg_right h (sq_nonneg |x|)
    rw [← sq_abs]
    linarith only [hz,Real.abs_sub_sin_le x,sq_nonneg |x|]
  have hx := mul_le_mul_of_nonneg_right h (abs_nonneg x)
  linarith only [abs_sub (sin x) x,Real.abs_sin_le_abs (x:=x),hx,sq_abs x]

theorem smooth_abs (y : ℝ) : |smooth y| ≤ 2*a^2 := by
  rw [smooth,abs_mul,abs_sq,mul_comm]
  have hx := Real.abs_cos_le_one (y/a)
  exact mul_le_mul_of_nonneg_right (by
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hx).1,(abs_le.mp hx).2]) (sq_nonneg _)

theorem ds_abs (y : ℝ) : |ds y| ≤ a := by
  rw [ds,abs_mul,abs_of_pos apos]
  exact mul_le_of_le_one_right apos.le (Real.abs_sin_le_one _)

theorem ds_y (y : ℝ) : |ds y| ≤ |y| := by
  rw [ds,abs_mul,abs_of_pos apos]
  apply le_trans (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs apos.le)
  rw [abs_div,abs_of_pos apos,mul_div_cancel₀ _ apos.ne']

theorem dds_abs (y : ℝ) : |dds y| ≤ 1 := Real.abs_cos_le_one _

theorem oscillation_abs (y : ℝ) : |oscillation y| ≤ b := by
  rw [oscillation,abs_mul,abs_of_pos bpos]
  exact mul_le_of_le_one_right bpos.le (Real.abs_sin_le_one _)

theorem do₁_abs (y : ℝ) : |do₁ y| ≤ 1 := Real.abs_cos_le_one _

theorem do₂_abs (y : ℝ) : |do₂ y| ≤ 1/b := by
  rw [do₂,abs_div,abs_neg,abs_of_pos bpos]
  exact div_le_div_of_nonneg_right (Real.abs_sin_le_one _) bpos.le

theorem wide_gradient (x y : ℝ) : |wide x * (ds y-y)| ≤ 1e-14*y^2 := by
  have hi := mul_le_mul_of_nonneg_left (sin_est (y/a)) apos.le
  rw [← abs_of_pos apos,← abs_mul,abs_of_pos apos,mul_sub,mul_div_cancel₀ _ apos.ne'] at hi
  rw [abs_mul]
  apply le_trans (mul_le_mul (wide_abs x) hi (abs_nonneg _) lampos.le)
  rw [div_pow,show a * (y^2/a^2) = y^2/a by have := apos; field_simp]
  have hp := apos
  field_simp
  unfold a
  exact le_of_eq (by ring)

theorem wide_curvature (x y : ℝ) : |wide x * (dds y-1)| ≤ 1e-14*|y| := by
  rw [abs_mul]
  apply le_trans (mul_le_mul (wide_abs x) (cos_est (y/a)) (abs_nonneg _) lampos.le)
  rw [abs_div,abs_of_pos apos]
  have hp := apos
  field_simp
  unfold a
  exact le_of_eq (by ring)

theorem tiny_curvature (x y : ℝ) : |tiny x*do₂ y| ≤ 1.001e-9*h := by
  rw [abs_mul]
  apply le_trans (mul_le_mul (tiny_abs x) (do₂_abs y) (abs_nonneg _) (by positivity))
  have hp := bpos
  field_simp
  unfold b
  exact le_of_eq (by ring)

theorem soft_x (x y : ℝ) : |dw x*smooth y| ≤ 1e-100*h^3 := by
  rw [abs_mul]
  have hp := Wpos
  have hl := lampos
  apply le_trans (mul_le_mul (dw_abs x) (smooth_abs y) (abs_nonneg _) (by positivity))
  unfold W a lam
  linarith only [pow_pos hpos 3]

theorem soft_xy (x y : ℝ) : |dw x*ds y| ≤ 1e-350*h*|y| := by
  rw [abs_mul]
  have hp := Wpos
  have hl := lampos
  apply le_trans (mul_le_mul (dw_abs x) (ds_y y) (abs_nonneg _) (by positivity))
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  unfold W lam
  linarith only [hpos]

theorem soft_cross (x y : ℝ) : |dw x*ds y| ≤ 1e-250*h^2 := by
  rw [abs_mul]
  have hp := Wpos
  have hl := lampos
  apply le_trans (mul_le_mul (dw_abs x) (ds_abs y) (abs_nonneg _) (by positivity))
  unfold W a lam
  linarith only [sq_nonneg h]

theorem soft_xx (x y : ℝ) : |ddw x*smooth y| ≤ 1e-600*h^3 := by
  rw [abs_mul]
  have hp := Wpos
  have hl := lampos
  apply le_trans (mul_le_mul (ddw_abs x) (smooth_abs y) (abs_nonneg _) (by positivity))
  unfold W a lam
  linarith only [pow_pos hpos 3]

theorem pulse_xx (x y : ℝ) : |ddt x*oscillation y| ≤ 2e17*h^3 := by
  rw [abs_mul]
  apply le_trans (mul_le_mul (ddt_abs x) (oscillation_abs y) (abs_nonneg _) (by positivity))
  unfold b
  linarith only [pow_pos hpos 3]

theorem pulse_cross (x y : ℝ) : |dt x*do₁ y| ≤ 12012*h^2 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (do₁_abs _)).trans (dt_abs _)

end Profile

end AcceleratedCubic.Excursion
