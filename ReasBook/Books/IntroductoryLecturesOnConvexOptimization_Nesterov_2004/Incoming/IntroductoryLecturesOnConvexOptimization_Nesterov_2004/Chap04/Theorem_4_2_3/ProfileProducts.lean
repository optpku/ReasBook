/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileChanges
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Joint Lipschitz bounds on each Hessian correction
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

theorem product {f g : ℝ → ℝ} {A B a' b' x y z w d : ℝ}
    (hf : Change f A) (hg : Change g B) (hf' : |f x| ≤ a') (hg' : |g w| ≤ b')
    (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hu : a'*B ≤ 1e-6) (hv : b'*A ≤ 1e-6)
    (h₁ : |x-z| ≤ d) (h₂ : |y-w| ≤ d) :
    |f x*g y - f z*g w| ≤ 2e-6*d := by
  have h₃ : |f x*(g y-g w)| ≤ 1e-6*d := by
    rw [abs_mul]
    apply le_trans (mul_le_mul hf' ((hg y w).trans (mul_le_mul_of_nonneg_left h₂ hb))
      (abs_nonneg _) ((abs_nonneg _).trans hf'))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu ((abs_nonneg _).trans h₂)
  have h₄ : |g w*(f x-f z)| ≤ 1e-6*d := by
    rw [abs_mul]
    apply le_trans (mul_le_mul hg' ((hf x z).trans (mul_le_mul_of_nonneg_left h₁ ha))
      (abs_nonneg _) ((abs_nonneg _).trans hg'))
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hv ((abs_nonneg _).trans h₁)
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp h₃).1,(abs_le.mp h₃).2,
    (abs_le.mp h₄).1,(abs_le.mp h₄).2]

variable {x y z w d : ℝ} (h₁ : |x-z| ≤ d) (h₂ : |y-w| ≤ d)

include h₁ h₂

theorem soft1 :
    |ddw x*smooth y-ddw z*smooth w| ≤ 2e-6*d := by
  apply product ddw_change smooth_change (ddw_small x) (smooth_abs w)
    (by norm_num) zero_le_one (by norm_num) _ h₁ h₂
  linarith only [pow_le_one₀ apos.le a_le (n:=2)]

theorem soft2 :
    |dw x*ds y-dw z*ds w| ≤ 2e-6*d := by
  apply product dw_change ds_change (dw_small x) (ds_abs w)
    (by norm_num) zero_le_one (by norm_num) _ h₁ h₂
  linarith only [a_le]

theorem soft3 :
    |wide x*dds y-wide z*dds w| ≤ 2e-6*d := by
  apply product wide_change dds_change (wide_abs x) (dds_abs w)
    (by norm_num) (div_nonneg zero_le_one apos.le) _ (by norm_num) h₁ h₂
  rw [← mul_div_assoc,mul_one]
  apply (div_le_iff₀ apos).mpr
  unfold a
  linarith only [lampos]

theorem short1 :
    |ddt x*oscillation y-ddt z*oscillation w| ≤ 2e-6*d := by
  apply product ddt_change oscillation_change (ddt_small x) (oscillation_abs w)
    (by norm_num) zero_le_one (by norm_num) _ h₁ h₂
  linarith only [b_le]

omit h₁ h₂ in
theorem tiny_rate : 12012*h^2*(1/b) ≤ 1e-6 := by
  rw [← mul_div_assoc,mul_one]
  apply (div_le_iff₀ bpos).mpr
  unfold b
  linarith only [mul_le_mul_of_nonneg_right size.tiny hpos.le,hpos]

theorem short2 :
    |dt x*do₁ y-dt z*do₁ w| ≤ 2e-6*d := by
  exact product dt_change do₁_change (dt_abs x) (do₁_abs w)
    (by norm_num) (div_nonneg zero_le_one bpos.le) tiny_rate (by norm_num) h₁ h₂

theorem short3 :
    |tiny x*do₂ y-tiny z*do₂ w| ≤ 2e-6*d := by
  apply product tiny_change do₂_change (tiny_abs x) (do₂_abs w)
    (by positivity) (by positivity) _ (by rw [mul_comm]; exact tiny_rate) h₁ h₂
  rw [← mul_div_assoc,mul_one]
  apply (div_le_iff₀ (sq_pos_of_pos bpos)).mpr
  unfold b
  linarith only [sq_nonneg h]

end Profile

end AcceleratedCubic.Excursion
