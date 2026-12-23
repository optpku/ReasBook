/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileProducts
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileRank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A unit Lipschitz bound for Hessian quadratic forms
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x y z w d : ℝ} (h₁ : |x-z| ≤ d) (h₂ : |y-w| ≤ d)
    (hr : |radius x y-radius z w| ≤ d)

include h₁ h₂ hr

theorem cap_lip :
    |pxx x y-pxx z w| ≤ 1e-8*d ∧
    |pxy x y-pxy z w| ≤ 1e-8*d ∧ |pyy x y-pyy z w| ≤ 1e-8*d := by
  have ht : 0 ≤ radius z w := Real.sqrt_nonneg _
  have hs : 0 ≤ radius x y := Real.sqrt_nonneg _
  have ha := rank_lip ht hs (x_le x y) (x_le x y) (x_le z w) (x_le z w) h₁ h₁ hr
  have hb := rank_lip ht hs (x_le x y) (y_le x y) (x_le z w) (y_le z w) h₁ h₂ hr
  have hc := rank_lip ht hs (y_le x y) (y_le x y) (y_le z w) (y_le z w) h₂ h₂ hr
  have hd := (grad_lip ht hs).trans (div_le_div_of_nonneg_right hr (sq_nonneg _))
  have hp := (abs_nonneg _).trans h₁
  unfold R at ha hb hc hd
  unfold pxx pxy pyy
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
      (abs_le.mp ha).1,(abs_le.mp ha).2,hp]
  · constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,hp]
  constructor <;> linarith only [(abs_le.mp hd).1,(abs_le.mp hd).2,
    (abs_le.mp hc).1,(abs_le.mp hc).2,hp]

theorem entries :
    |(field x y).xx-(field z w).xx| ≤ 0.01*d ∧
    |(field x y).xy-(field z w).xy| ≤ 0.01*d ∧
    |(field x y).yy-(field z w).yy| ≤ 0.97*d := by
  obtain ⟨ha,hb,hc⟩ := cap_lip h₁ h₂ hr
  have hp := (abs_nonneg _).trans h₁
  have ht := (ddq_change x z).trans (mul_le_mul_of_nonneg_left h₁ (by norm_num))
  have hu : |(|y|)-(|w|)| ≤ d := (abs_abs_sub_abs_le_abs_sub _ _).trans h₂
  dsimp only [field]
  refine ⟨abs_le.mpr ?_,abs_le.mpr ?_,abs_le.mpr ?_⟩
  · have hj := soft1 h₁ h₂
    have hk := short1 h₁ h₂
    constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,
      (abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp hk).1,(abs_le.mp hk).2,
      (abs_le.mp ht).1,(abs_le.mp ht).2,hp]
  · have hj := soft2 h₁ h₂
    have hk := short2 h₁ h₂
    constructor <;> linarith only [(abs_le.mp hb).1,(abs_le.mp hb).2,
      (abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp hk).1,(abs_le.mp hk).2,hp]
  have hj := soft3 h₁ h₂
  have hk := short3 h₁ h₂
  constructor <;> linarith only [(abs_le.mp hc).1,(abs_le.mp hc).2,
    (abs_le.mp hj).1,(abs_le.mp hj).2,(abs_le.mp hk).1,(abs_le.mp hk).2,
    (abs_le.mp hu).1,(abs_le.mp hu).2,hp]

theorem quadratic (u v : ℝ) :
    |((field x y).xx-(field z w).xx)*u^2+
      2*((field x y).xy-(field z w).xy)*u*v+
      ((field x y).yy-(field z w).yy)*v^2| ≤ d*(u^2+v^2) := by
  obtain ⟨ha,hb,hc⟩ := entries h₁ h₂ hr
  have hp := (abs_nonneg _).trans h₁
  have ht : |u*v| ≤ (u^2+v^2)/2 := by
    rw [abs_le]
    constructor <;> linarith only [sq_nonneg (u+v),sq_nonneg (u-v)]
  have hj := mul_le_mul hb ht (abs_nonneg _) (by positivity)
  rw [← abs_mul,abs_le] at hj
  rw [abs_le]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right (abs_le.mp ha).1 (sq_nonneg u),
    mul_le_mul_of_nonneg_right (abs_le.mp ha).2 (sq_nonneg u),
    mul_le_mul_of_nonneg_right (abs_le.mp hc).1 (sq_nonneg v),
    mul_le_mul_of_nonneg_right (abs_le.mp hc).2 (sq_nonneg v),hj.1,hj.2,
    mul_nonneg hp (sq_nonneg u),mul_nonneg hp (sq_nonneg v)]

end Profile

end AcceleratedCubic.Excursion
