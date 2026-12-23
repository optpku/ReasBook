/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileOutside
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Lipschitz estimates for the radial Hessian, including the origin
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

variable {r s x y u v d : ℝ}

theorem grad_lip_left (_hs : 0 ≤ s) (h : s ≤ r) :
    0 ≤ capGrad s-capGrad r ∧ capGrad s-capGrad r ≤ (r-s)/R^2 := by
  have hp := Rpos
  unfold capGrad
  split_ifs with h₁ h₂ h₃
  · constructor <;> field_simp <;> linarith only [h]
  · have hr : 0 < r := by linarith
    constructor <;> field_simp <;>
      linarith only [mul_le_mul_of_nonneg_right h₁ hr.le,sq_nonneg (r-R),
        mul_le_mul_of_nonneg_right (le_of_not_ge h₂) hp.le]
  · linarith
  have hi : 0 < s := by linarith
  have hr : 0 < r := hi.trans_le h
  have hh : R^2 ≤ s*r := by
    rw [sq]
    exact mul_le_mul (le_of_not_ge h₁) (le_of_not_ge h₃) hp.le hi.le
  constructor <;> field_simp <;> linarith only [h,mul_le_mul_of_nonneg_left hh (sub_nonneg.mpr h)]

theorem grad_lip (hs : 0 ≤ s) (hr : 0 ≤ r) :
    |capGrad s-capGrad r| ≤ |r-s| /R^2 := by
  rcases le_total s r with h|h
  · obtain ⟨hl,hu⟩ := grad_lip_left hs h
    rw [abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr h)]
    exact hu
  obtain ⟨hl,hu⟩ := grad_lip_left hr h
  rw [abs_sub_comm,abs_sub_comm r s,abs_of_nonneg hl,abs_of_nonneg (sub_nonneg.mpr h)]
  exact hu

theorem rank_eq (r : ℝ) : capRank r = 1/(r*(max R r)^2) := by
  rw [capRank]
  split_ifs with ht
  · rw [max_eq_left ht]
  rw [max_eq_right (le_of_not_ge ht),show r*r^2=r^3 by ring]

theorem rank_nonneg (hs : 0 ≤ s) : 0 ≤ capRank s := by
  rw [rank_eq]
  positivity

theorem rank_self (hr : 0 ≤ r) : capRank r*r ≤ 1/R^2 := by
  rcases hr.eq_or_lt with e|e
  · rw [← e,mul_zero]
    positivity
  have ht := (Rpos.trans_le (le_max_left R r))
  rw [rank_eq,show 1/(r*(max R r)^2)*r=1/(max R r)^2 by field_simp]
  exact one_div_le_one_div_of_le (sq_pos_of_pos Rpos)
    (pow_le_pow_left₀ Rpos.le (le_max_left _ _) 2)

theorem rank_diff (hs : 0 ≤ s) (h : s ≤ r) :
    |capRank s-capRank r| *s^2 ≤ 3*(r-s)/R^2 := by
  have hp := Rpos
  rcases hs.eq_or_lt with he|he
  · rw [← he,zero_pow (by norm_num : (2:ℕ) ≠ 0),mul_zero]
    exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (by linarith))) (sq_nonneg _)
  let a₀ := max R s
  let b₀ := max R r
  have ha : s ≤ a₀ := le_max_right _ _
  have hb : R ≤ a₀ := le_max_left _ _
  have hab : a₀ ≤ b₀ := max_le_max le_rfl h
  have hi : b₀-a₀ ≤ r-s := by
    apply sub_le_iff_le_add.mpr
    apply max_le <;> linarith only [h,ha,hb]
  have hr := he.trans_le h
  have h₁ := hp.trans_le hb
  have h₂ := h₁.trans_le hab
  have h₃ : s*a₀^2 ≤ r*b₀^2 :=
    mul_le_mul h (pow_le_pow_left₀ h₁.le hab 2) (sq_nonneg _) hr.le
  rw [rank_eq,rank_eq]
  change |1/(s*a₀^2)-1/(r*b₀^2)| *s^2 ≤ _
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity) h₃))]
  apply le_trans (b:=3*(r-s)/a₀^2)
  · have hk : s*a₀ ≤ r*b₀ := mul_le_mul h hab h₁.le hr.le
    have hm : s^2*(b₀+a₀) ≤ 2*r*b₀^2 := by
      have hsa := ha.trans hab
      have ht := mul_le_mul h hsa he.le hr.le
      have hq := mul_le_mul ht (add_le_add le_rfl hab)
        (show 0 ≤ b₀+a₀ by positivity) (by positivity)
      linarith only [hq]
    field_simp
    linarith only [mul_le_mul_of_nonneg_left hm (sub_nonneg.mpr hab),
      mul_le_mul_of_nonneg_right hi (show 0 ≤ 2*r*b₀^2 by positivity),
      mul_nonneg (sq_nonneg (r-s)) (sq_nonneg b₀)]
  exact div_le_div_of_nonneg_left (by linarith) (sq_pos_of_pos hp)
    (pow_le_pow_left₀ hp.le hb 2)

theorem rank_lip_left (hs : 0 ≤ s) (h : s ≤ r)
    (_hx : |x| ≤ r) (hy : |y| ≤ r) (hu : |u| ≤ s) (hv : |v| ≤ s)
    (h₁ : |x-u| ≤ d) (h₂ : |y-v| ≤ d) (hd : r-s ≤ d) :
    |capRank r*x*y-capRank s*u*v| ≤ 5*d/R^2 := by
  have hr := hs.trans h
  have hk := rank_nonneg hr
  have hp : 0 ≤ d := (sub_nonneg.mpr h).trans hd
  have ha : |capRank r*(x-u)*y| ≤ d/R^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hk]
    have ht := mul_le_mul h₁ hy (abs_nonneg y) hp
    have hz := rank_self hr
    unfold R at hz ⊢
    linarith only [mul_le_mul_of_nonneg_left ht hk,
      mul_le_mul_of_nonneg_right hz hp]
  have hb : |capRank r*u*(y-v)| ≤ d/R^2 := by
    rw [abs_mul,abs_mul,abs_of_nonneg hk]
    have ht := mul_le_mul (hu.trans h) h₂ (abs_nonneg _) hr
    have hz := rank_self hr
    unfold R at hz ⊢
    linarith only [mul_le_mul_of_nonneg_left ht hk,
      mul_le_mul_of_nonneg_right hz hp]
  have hc : |(capRank s-capRank r)*u*v| ≤ 3*d/R^2 := by
    rw [abs_mul,abs_mul,mul_assoc]
    have ht := mul_le_mul hu hv (abs_nonneg _) hs
    rw [← sq] at ht
    exact (mul_le_mul_of_nonneg_left ht (abs_nonneg _)).trans
      ((rank_diff hs h).trans (div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)))
  unfold R at ha hb hc ⊢
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp ha).1,(abs_le.mp ha).2,(abs_le.mp hb).1,
    (abs_le.mp hb).2,(abs_le.mp hc).1,(abs_le.mp hc).2]

theorem rank_lip (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hx : |x| ≤ r) (hy : |y| ≤ r) (hu : |u| ≤ s) (hv : |v| ≤ s)
    (h₁ : |x-u| ≤ d) (h₂ : |y-v| ≤ d) (hd : |r-s| ≤ d) :
    |capRank r*x*y-capRank s*u*v| ≤ 5*d/R^2 := by
  rcases le_total s r with h|h
  · exact rank_lip_left hs h hx hy hu hv h₁ h₂ ((le_abs_self _).trans hd)
  rw [abs_sub_comm]
  rw [abs_sub_comm] at h₁ h₂ hd
  exact rank_lip_left hr h hu hv hx hy h₁ h₂ ((le_abs_self _).trans hd)

end Profile

end AcceleratedCubic.Excursion
