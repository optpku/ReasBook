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
# The axial correction and its triangular second derivative
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {x m : ℝ}

theorem hat_right (hm : 0 ≤ m) (hx : m ≤ x) :
    hat m x = 0 ∧ dhat m x = 0 ∧ ddhat m x = 0 := by
  have h₁ : m-x ≤ 0 := by linarith
  have h₂ : -x ≤ 0 := by linarith
  have h₃ : -m-x ≤ 0 := by linarith
  simp [hat,dhat,ddhat,abs_of_nonneg (hm.trans hx),max_eq_right h₁,
    max_eq_right h₂,max_eq_right h₃]

theorem hat_left (hm : 0 ≤ m) (hx : x ≤ -m) :
    hat m x = -m^2*x ∧ dhat m x = -m^2 ∧ ddhat m x = 0 := by
  have h₁ : 0 ≤ m-x := by linarith
  have h₂ : 0 ≤ -x := by linarith
  have h₃ : 0 ≤ -m-x := by linarith
  have h₄ : m- -x ≤ 0 := by linarith
  simp only [hat,dhat,ddhat,abs_of_nonpos (show x ≤ 0 by linarith),max_eq_left h₁,
    max_eq_left h₂,max_eq_left h₃,max_eq_right h₄]
  constructor
  · ring
  exact ⟨by ring,trivial⟩

theorem hat_mid (hm : 0 ≤ m) (hl : -m ≤ x) (hu : x ≤ m) :
    0 ≤ hat m x ∧ -m^2 ≤ dhat m x ∧ dhat m x ≤ 0 := by
  have h₁ : 0 ≤ m-x := by linarith
  have h₃ : -m-x ≤ 0 := by linarith
  rw [hat,dhat,max_eq_left h₁,max_eq_right h₃]
  rcases le_total x 0 with k|k
  · rw [max_eq_left (by linarith : 0 ≤ -x)]
    have hi : 0 ≤ m+x := by linarith
    have he := pow_le_pow_left₀ (show 0 ≤ -x by linarith)
      (show -x ≤ m by linarith) 2
    have ha := mul_nonneg hm (neg_nonneg.mpr k)
    refine ⟨?_,?_,?_⟩
    · linarith only [pow_nonneg (neg_nonneg.mpr k) 3,
        pow_le_pow_left₀ (show 0 ≤ 2*(-x) by linarith)
          (show 2*(-x) ≤ m-x by linarith) 3]
    · linarith only [sq_nonneg (m+x)]
    linarith only [he,ha,sq_nonneg m]
  rw [max_eq_right (by linarith : -x ≤ 0)]
  norm_num
  refine ⟨by positivity,?_,?_⟩
  · linarith only [pow_le_pow_left₀ h₁ (show m-x ≤ m by linarith) 2,sq_nonneg m]
  linarith only [sq_nonneg (m-x)]

theorem hat_bounds (hm : 0 ≤ m) (x : ℝ) :
    0 ≤ hat m x ∧ -m^2 ≤ dhat m x ∧ dhat m x ≤ 0 := by
  rcases le_total m x with h|h
  · obtain ⟨h₁,h₂,_⟩ := hat_right hm h
    rw [h₁,h₂]
    exact ⟨le_rfl,neg_nonpos.mpr (sq_nonneg _),le_rfl⟩
  rcases le_total x (-m) with k|k
  · obtain ⟨h₁,h₂,_⟩ := hat_left hm k
    rw [h₁,h₂]
    exact ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith [sq_nonneg m]) (by linarith),
      le_rfl,neg_nonpos.mpr (sq_nonneg _)⟩
  exact hat_mid hm k h

theorem q_nonneg (x : ℝ) : 0 ≤ q x := by
  have hu := (hat_bounds (show (0:ℝ) ≤ 1 by norm_num) (x-D)).1
  have hv := (hat_bounds (show (0:ℝ) ≤ 2 by norm_num) ((x-D)/W)).1
  have hh := hpos
  have hw := Wpos
  unfold q
  positivity

theorem dq_bounds (x : ℝ) : -5e26*h^3 ≤ dq x ∧ dq x ≤ 0 := by
  obtain ⟨hu,hu'⟩ := (hat_bounds (show (0:ℝ) ≤ 1 by norm_num) (x-D)).2
  obtain ⟨hv,hv'⟩ := (hat_bounds (show (0:ℝ) ≤ 2 by norm_num) ((x-D)/W)).2
  have hp := pow_nonneg hpos.le 3
  unfold dq
  constructor <;> linarith only [mul_le_mul_of_nonneg_left hu hp,
    mul_le_mul_of_nonneg_left hu' hp,mul_le_mul_of_nonneg_left hv hp,
    mul_le_mul_of_nonneg_left hv' hp]

theorem dq_bound (x : ℝ) : |dq x| ≤ 5e26*h^3 := by
  rw [abs_of_nonpos (dq_bounds x).2]
  linarith only [(dq_bounds x).1]

theorem ddq_bounds (x : ℝ) : 0 ≤ ddq x ∧ ddq x ≤ 3e26*h^3 := by
  have h₁ : 0 ≤ ddhat 1 (x-D) := le_max_right _ _
  have h₂ : 0 ≤ ddhat 2 ((x-D)/W) := le_max_right _ _
  have h₃ : ddhat 1 (x-D) ≤ 1 :=
    max_le (sub_le_self _ (abs_nonneg _)) zero_le_one
  have h₄ : ddhat 2 ((x-D)/W)/W ≤ 2 := by
    apply (div_le_iff₀ Wpos).mpr
    exact (max_le (sub_le_self _ (abs_nonneg _)) (by norm_num)).trans
      (by norm_num [W])
  have hh := hpos
  have hw := Wpos
  unfold ddq
  refine ⟨by positivity,?_⟩
  linarith only [mul_le_mul_of_nonneg_right (add_le_add h₃ h₄) (pow_nonneg hh.le 3)]

theorem ddq_soft (hx : |x-D| ≤ W) : 1e26*h^3/W ≤ ddq x := by
  have hi : |(x-D)/W| ≤ 1 := by
    rw [abs_div,abs_of_pos Wpos]
    exact (div_le_one Wpos).mpr hx
  have hj : 1 ≤ ddhat 2 ((x-D)/W) :=
    (show 1 ≤ 2-|(x-D)/W| by linarith).trans (le_max_left _ _)
  have hk : 0 ≤ ddhat 1 (x-D) := le_max_right _ _
  rw [div_eq_mul_one_div,ddq]
  apply mul_le_mul_of_nonneg_left _ (by have := hpos; positivity)
  exact (div_le_div_of_nonneg_right hj Wpos.le).trans (le_add_of_nonneg_left hk)

theorem ddq_sharp (hx : |x-D| ≤ 0.5) : 5e25*h^3 ≤ ddq x := by
  have hj : 0.5 ≤ ddhat 1 (x-D) :=
    (show 0.5 ≤ 1-|x-D| by linarith).trans (le_max_left _ _)
  have hk : 0 ≤ ddhat 2 ((x-D)/W)/W := div_nonneg (le_max_right _ _) Wpos.le
  unfold ddq
  linarith only [mul_le_mul_of_nonneg_left (add_le_add hj hk) (pow_nonneg hpos.le 3)]

theorem q_right (hx : D+2*W ≤ x) : q x = 0 ∧ dq x = 0 ∧ ddq x = 0 := by
  have hw : 1 ≤ W := by norm_num [W]
  obtain ⟨hu,hu',hu''⟩ := hat_right (show (0:ℝ) ≤ 1 by norm_num)
    (show 1 ≤ x-D by linarith)
  obtain ⟨hv,hv',hv''⟩ := hat_right (show (0:ℝ) ≤ 2 by norm_num)
    (show 2 ≤ (x-D)/W by apply (le_div_iff₀ Wpos).mpr; linarith)
  simp [q,dq,ddq,hu,hu',hu'',hv,hv',hv'']

theorem far : 10*W+1e30 ≤ D := by norm_num [D,W]

theorem q_left (hx : x ≤ 0) : dq x = -5e26*h^3 ∧ ddq x = 0 := by
  have hw : 1 ≤ W := by norm_num [W]
  obtain ⟨_,hu',hu''⟩ := hat_left (show (0:ℝ) ≤ 1 by norm_num)
    (show x-D ≤ -1 by linarith only [hx,far,hw])
  obtain ⟨_,hv',hv''⟩ := hat_left (show (0:ℝ) ≤ 2 by norm_num)
    (show (x-D)/W ≤ -2 by
      apply (div_le_iff₀ Wpos).mpr
      linarith only [hx,far,hw])
  rw [dq,ddq,hu',hu'',hv',hv'']
  constructor <;> ring

end Profile

end AcceleratedCubic.Excursion
