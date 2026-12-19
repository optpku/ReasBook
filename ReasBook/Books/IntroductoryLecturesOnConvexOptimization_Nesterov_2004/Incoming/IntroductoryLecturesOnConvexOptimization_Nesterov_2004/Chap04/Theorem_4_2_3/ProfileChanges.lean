/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileDeriv
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileCurvature
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileWaves
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Global Lipschitz estimates on the scalar coefficients
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

open Real

def Change (g : ℝ → ℝ) (k : ℝ) : Prop := ∀ x y, |g x-g y| ≤ k*|x-y|

theorem change_deriv {g g' : ℝ → ℝ} {k : ℝ}
    (hg : ∀ x, HasDerivAt g (g' x) x) (hb : ∀ x, |g' x| ≤ k) : Change g k := by
  intro x y
  simpa only [Real.norm_eq_abs] using (convex_univ : Convex ℝ (Set.univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le (f:=g) (f':=g') (C:=k)
    (fun z _ => (hg z).hasDerivWithinAt) (fun z _ => by rw [Real.norm_eq_abs]; exact hb z)
    (Set.mem_univ y) (Set.mem_univ x)

theorem ddp_change : Change ddp 72 := by
  intro x y
  let f (t : ℝ) := max (1-t^2) 0
  have he (t : ℝ) : ddp t = 24*f t-30*(f t)^2 := by
    unfold ddp f
    rcases le_total (1-t^2) 0 with ht|ht
    · rw [max_eq_right ht]; ring
    rw [max_eq_left ht]; ring
  have h₁ (t : ℝ) : 0 ≤ f t := le_max_right _ _
  have h₂ (t : ℝ) : f t ≤ 1 := max_le (by linarith only [sq_nonneg t]) zero_le_one
  have hl : |f x-f y| ≤ 2*|x-y| := by
    have ha := clamp_lip y x
    rw [abs_sub_comm y x] at ha
    exact abs_le.mpr ⟨by unfold f; linarith only [ha],clamp_lip _ _⟩
  have hu : |24-30*(f x+f y)| ≤ 36 := by
    rw [abs_le]
    constructor <;> linarith only [h₁ x,h₁ y,h₂ x,h₂ y]
  rw [he,he,show 24*f x-30*(f x)^2-(24*f y-30*(f y)^2) =
    (24-30*(f x+f y))*(f x-f y) by ring,abs_mul]
  linarith only [mul_le_mul hu hl (abs_nonneg _) (by norm_num)]

theorem ddhat_change (m : ℝ) : Change (ddhat m) 1 := by
  intro x y
  have hi (u v : ℝ) : ddhat m u-ddhat m v ≤ |u-v| := by
    unfold ddhat
    apply sub_le_iff_le_add.mpr
    apply max_le
    · have hl := abs_sub_abs_le_abs_sub v u
      rw [abs_sub_comm v u] at hl
      linarith only [hl,le_max_left (m-|v|) 0]
    exact add_nonneg (abs_nonneg _) (le_max_right _ _)
  have hu := hi y x
  rw [abs_sub_comm y x] at hu
  rw [one_mul]
  exact abs_le.mpr ⟨by linarith only [hu],hi x y⟩

theorem ddq_change : Change ddq 1e-8 := by
  intro x y
  have hh := ddhat_change 1 (x-D) (y-D)
  have hk := ddhat_change 2 ((x-D)/W) ((y-D)/W)
  rw [sub_sub_sub_cancel_right,one_mul] at hh
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos Wpos,one_mul] at hk
  have hp : |ddhat 1 (x-D)+ddhat 2 ((x-D)/W)/W -
      (ddhat 1 (y-D)+ddhat 2 ((y-D)/W)/W)| ≤ 2*|x-y| := by
    unfold W at hk ⊢
    rw [abs_le]
    constructor <;> linarith only [(abs_le.mp hk).1,(abs_le.mp hk).2,
      (abs_le.mp hh).1,(abs_le.mp hh).2,abs_nonneg (x-y)]
  have ht := hpos
  rw [ddq,ddq,← mul_sub,abs_mul,abs_of_pos (show 0 < 1e26*h^3 by positivity)]
  apply (mul_le_mul_of_nonneg_left hp (by positivity)).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    (by linarith only [pow_le_pow_left₀ hpos.le size.tiny 3]) (abs_nonneg _)

theorem ddw_change : Change ddw 1e-8 := by
  intro x y
  have ht := ddp_change ((x-D)/W) ((y-D)/W)
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos Wpos] at ht
  rw [ddw,ddw,← mul_sub,abs_mul,abs_div,abs_neg,abs_of_pos mupos,abs_sq]
  apply le_trans (mul_le_mul_of_nonneg_left ht (div_nonneg mupos.le (sq_nonneg W)))
  unfold W
  linarith only [mul_le_mul_of_nonneg_right (mule.trans lamval) (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem ddt_change : Change ddt 1e-8 := by
  intro x y
  have ht := ddp_change (2*(x-D)) (2*(y-D))
  rw [← mul_sub,sub_sub_sub_cancel_right,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at ht
  rw [ddt,ddt,← mul_sub,abs_mul,abs_mul,abs_neg,abs_of_pos (by norm_num : (0:ℝ)<4004),abs_sq]
  apply le_trans (mul_le_mul_of_nonneg_left ht (by positivity))
  linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hpos.le size.tiny 2)
    (abs_nonneg (x-y)),abs_nonneg (x-y)]

theorem dw_small (x : ℝ) : |dw x| ≤ 1e-8 := by
  have hh := dw_abs x
  unfold W at hh
  linarith only [hh,lamval]

theorem ddw_small (x : ℝ) : |ddw x| ≤ 1e-8 := by
  have hh := ddw_abs x
  unfold W at hh
  linarith only [hh,lamval]

theorem dt_small (x : ℝ) : |dt x| ≤ 1e-8 := by
  linarith only [dt_abs x,pow_le_pow_left₀ hpos.le size.tiny 2]

theorem ddt_small (x : ℝ) : |ddt x| ≤ 1e-8 := by
  linarith only [ddt_abs x,pow_le_pow_left₀ hpos.le size.tiny 2]

theorem dw_change : Change dw 1e-8 := change_deriv dw_deriv ddw_small
theorem dt_change : Change dt 1e-8 := change_deriv dt_deriv ddt_small
theorem wide_change : Change wide 1e-8 := change_deriv wide_deriv dw_small
theorem tiny_change : Change tiny (12012*h^2) := change_deriv tiny_deriv dt_abs

theorem a_le : a ≤ 1 := by unfold a; linarith only [lamval]
theorem b_le : b ≤ 1 := by unfold b; linarith only [size.tiny]

theorem smooth_change : Change smooth 1 :=
  change_deriv smooth_deriv (fun y => (ds_abs y).trans a_le)
theorem ds_change : Change ds 1 := change_deriv ds_deriv dds_abs
theorem oscillation_change : Change oscillation 1 := change_deriv oscillation_deriv do₁_abs
theorem do₁_change : Change do₁ (1/b) := change_deriv do₁_deriv do₂_abs

theorem dds_change : Change dds (1/a) := by
  intro x y
  apply le_trans (abs_cos_sub_cos_le _ _)
  rw [← sub_div,abs_div,abs_of_pos apos]
  exact le_of_eq (by ring)

theorem do₂_change : Change do₂ (1/b^2) := by
  intro x y
  rw [do₂,do₂,← sub_div,neg_sub_neg,abs_div,abs_of_pos bpos]
  apply le_trans (div_le_div_of_nonneg_right (abs_sin_sub_sin_le _ _) bpos.le)
  rw [← sub_div,abs_div,abs_sub_comm,abs_of_pos bpos]
  exact le_of_eq (by ring)

end Profile

end AcceleratedCubic.Excursion
