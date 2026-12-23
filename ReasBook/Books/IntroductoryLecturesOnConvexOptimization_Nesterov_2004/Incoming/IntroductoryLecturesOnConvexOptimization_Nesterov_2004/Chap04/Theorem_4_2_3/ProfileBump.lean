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
# Support and derivative bounds for the two perturbations
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x y : ℝ}

theorem p_zero (hx : 1 ≤ |x|) : p x = 0 ∧ dp x = 0 ∧ ddp x = 0 := by
  have he := pow_le_pow_left₀ (by norm_num) hx 2
  rw [sq_abs] at he
  simp [p,dp,ddp,max_eq_right (show 1-x^2 ≤ 0 by linarith)]

theorem p_bounds (x : ℝ) : 0 ≤ p x ∧ p x ≤ 1 := by
  unfold p
  have ha := le_max_right (1-x^2) 0
  have hb := max_le (show 1-x^2 ≤ 1 by linarith only [sq_nonneg x]) zero_le_one
  exact ⟨pow_nonneg ha 3,pow_le_one₀ ha hb⟩

theorem p_order (h : |x| ≤ |y|) : p y ≤ p x := by
  have ht := pow_le_pow_left₀ (abs_nonneg x) h 2
  rw [sq_abs,sq_abs] at ht
  exact pow_le_pow_left₀ (le_max_right _ 0)
    (max_le_max (sub_le_sub_left ht 1) le_rfl) 3

theorem p_local (x : ℝ) : 1-3*x^2 ≤ p x := by
  rcases le_total 1 |x| with hi|hi
  · have he := pow_le_pow_left₀ (by norm_num) hi 2
    rw [sq_abs] at he
    linarith only [he,(p_bounds x).1]
  have he := pow_le_pow_left₀ (abs_nonneg x) hi 2
  rw [sq_abs] at he
  have ht : 0 ≤ 1-x^2 := by linarith
  rw [p,max_eq_left ht]
  linarith only [mul_nonneg (pow_nonneg (sq_nonneg x) 2)
    (show 0 ≤ 3-x^2 by linarith only [ht])]

theorem dp_local (x : ℝ) : |dp x| ≤ 6*|x| := by
  have ha := le_max_right (1-x^2) 0
  have hb := max_le (show 1-x^2 ≤ 1 by linarith only [sq_nonneg x]) zero_le_one
  rw [dp,abs_mul,abs_mul,abs_neg,abs_of_pos (show (0:ℝ) < 6 by norm_num),abs_sq]
  exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ ha hb)

theorem dp_bound (x : ℝ) : |dp x| ≤ 6 := by
  rcases le_total 1 |x| with h|h
  · rw [(p_zero h).2.1]; norm_num
  linarith only [dp_local x,h]

theorem ddp_bound (x : ℝ) : |ddp x| ≤ 30 := by
  rcases le_total 1 |x| with h|h
  · rw [(p_zero h).2.2]; norm_num
  have ht := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs] at ht
  have ha := le_max_right (1-x^2) 0
  have hb := max_le (show 1-x^2 ≤ 1 by linarith only [sq_nonneg x]) zero_le_one
  have hi := mul_le_of_le_one_right (sq_nonneg x) hb
  unfold ddp
  rw [abs_le]
  constructor <;> linarith only [hi,ht,mul_nonneg (sq_nonneg x) ha,
    sq_nonneg (max (1-x^2) 0),pow_le_one₀ ha hb (n:=2)]

theorem wide_bounds (x : ℝ) : -μ ≤ wide x ∧ wide x ≤ 0 := by
  have hm := mupos
  obtain ⟨hl,hu⟩ := p_bounds ((x-D)/W)
  unfold wide
  exact ⟨by linarith only [mul_le_mul_of_nonneg_left hu hm.le],
    mul_nonpos_of_nonpos_of_nonneg (by linarith) hl⟩

theorem wide_abs (x : ℝ) : |wide x| ≤ lam := by
  rw [abs_of_nonpos (wide_bounds x).2]
  linarith only [(wide_bounds x).1,mule]

theorem dw_abs (x : ℝ) : |dw x| ≤ 6*lam/W := by
  rw [dw,abs_mul,abs_div,abs_neg,abs_of_pos mupos,abs_of_pos Wpos]
  apply le_trans (mul_le_mul_of_nonneg_left (dp_bound _) (div_nonneg mupos.le Wpos.le))
  have hw := Wpos
  field_simp
  linarith only [mule]

theorem ddw_abs (x : ℝ) : |ddw x| ≤ 30*lam/W^2 := by
  rw [ddw,abs_mul,abs_div,abs_neg,abs_of_pos mupos,abs_sq]
  apply le_trans (mul_le_mul_of_nonneg_left (ddp_bound _)
    (div_nonneg mupos.le (sq_nonneg W)))
  have hw := Wpos
  field_simp
  linarith only [mule]

theorem tiny_abs (x : ℝ) : |tiny x| ≤ 1001*h^2 := by
  unfold tiny
  rw [abs_mul,abs_mul,abs_neg,abs_sq,abs_of_pos (show (0:ℝ)<1001 by norm_num),
    abs_of_nonneg (p_bounds _).1]
  exact mul_le_of_le_one_right (by positivity) (p_bounds _).2

theorem dt_abs (x : ℝ) : |dt x| ≤ 12012*h^2 := by
  rw [dt,abs_mul,abs_mul,abs_neg,abs_sq,abs_of_pos (show (0:ℝ)<2002 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left (dp_bound (2*(x-D))) (sq_nonneg h)]

theorem dt_local (x : ℝ) : |dt x| ≤ 24024*h^2*|x-D| := by
  rw [dt,abs_mul,abs_mul,abs_neg,abs_sq,abs_of_pos (show (0:ℝ)<2002 by norm_num)]
  have ht := dp_local (2*(x-D))
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at ht
  linarith only [mul_le_mul_of_nonneg_left ht (sq_nonneg h)]

theorem ddt_abs (x : ℝ) : |ddt x| ≤ 120120*h^2 := by
  rw [ddt,abs_mul,abs_mul,abs_neg,abs_sq,abs_of_pos (show (0:ℝ)<4004 by norm_num)]
  linarith only [mul_le_mul_of_nonneg_left (ddp_bound (2*(x-D))) (sq_nonneg h)]

theorem tiny_zero (hx : 0.5 ≤ |x-D|) : tiny x = 0 ∧ dt x = 0 ∧ ddt x = 0 := by
  have hj : 1 ≤ |2*(x-D)| := by
    rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)]
    linarith
  obtain ⟨h₁,h₂,h₃⟩ := p_zero hj
  simp [tiny,dt,ddt,h₁,h₂,h₃]

theorem wide_zero (hx : W ≤ |x-D|) : wide x = 0 ∧ dw x = 0 ∧ ddw x = 0 := by
  have hj : 1 ≤ |(x-D)/W| := by
    rw [abs_div,abs_of_pos Wpos]
    exact (one_le_div Wpos).mpr hx
  obtain ⟨h₁,h₂,h₃⟩ := p_zero hj
  simp [wide,dw,ddw,h₁,h₂,h₃]

end Profile

end AcceleratedCubic.Excursion
