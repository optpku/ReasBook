/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Theorem_4_2_3.ProfileHistoryIntermediate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Exact matching forces the remaining momentum to vanish
-/

noncomputable section

namespace AcceleratedCubic.Excursion

set_option exponentiation.threshold 16000

namespace Profile

namespace History

open Real Filter
open scoped Topology

def bias (n : ℕ) (r : ℝ) :=
  (trial n r).V (M n)^2 / ((trial n r).V (K n)+(trial n r).V (M n))

theorem bias_nonneg (n : ℕ) (r : ℝ) : 0 ≤ bias n r :=
  div_nonneg (sq_nonneg _) (add_nonneg ((trial n r).V_pos _) ((trial n r).V_pos _))

theorem remainder_bound (n : ℕ) {r : ℝ} (hr : r ∈ box) :
    (trial n r).S (M n) ≤ bias n r * (2*(trial n r).V (K n)) := by
  have h : (trial n r).V (M n) ≤ (trial n r).V (K n) :=
    Real.sqrt_le_sqrt ((trial n r).falling (q_pos n hr).le le_rfl (K_M n).le)
  have ha := (trial n r).V_pos (M n)
  rw [← (trial n r).square (sM_pos n hr)]
  rcases ha.eq_or_lt with ha|hp
  · rw [← ha]
    exact le_trans (by norm_num : (0:ℝ)^2 ≤ 0)
      (mul_nonneg (bias_nonneg _ _) (mul_nonneg (by norm_num) ((trial n r).V_pos _)))
  refine le_trans (b:=bias n r * ((trial n r).V (K n)+(trial n r).V (M n))) ?_
    (mul_le_mul_of_nonneg_left (by linarith only [h]) (bias_nonneg n r))
  rw [bias,div_mul_cancel₀ _ (by linarith only [h,hp])]

def basic (n : ℕ) (r : ℝ) :=
  fraction n*(trial n r).X (K n)+(1-fraction n)*(2/3*(trial n r).V (K n))

def drift (n : ℕ) (r : ℝ) := ((M n:ℝ)+3)*(trial n r).e/4

theorem bias_bound (n : ℕ) {r : ℝ} (hr : r ∈ box)
    (he : (trial n r).X (M n) = aim n r) :
    bias n r ≤ (aim n r+drift n r-basic n r)/((1-fraction n)*(2/3)) := by
  rw [le_div_iff₀ (mul_pos (sub_pos.mpr (xi_bounds n).2.2) (by norm_num))]
  have hl := (after n hr).1
  rw [he] at hl
  unfold expected avg Trial.mean at hl
  unfold drift basic bias
  linarith only [hl]

namespace Family

variable {r : ℕ → ℝ} (u : Family r)

include u

theorem basic_limit : Tendsto (fun n => basic n (r n)) atTop (𝓝 1) := by
  have h := (fraction_small.mul u.left_limit).add
    ((fraction_small.const_sub 1).mul (u.V_limit.const_mul (2/3)))
  norm_num at h
  exact h

theorem bias_limit (h : Matches r) : Tendsto (fun n => bias n (r n)) atTop (𝓝 0) := by
  have hh := ((u.aim_limit.add u.me_limit).sub u.basic_limit).div
    ((fraction_small.const_sub 1).mul_const (2/3)) (by norm_num)
  rw [add_zero,sub_self,zero_div] at hh
  refine squeeze_zero' (Eventually.of_forall fun n => bias_nonneg n (r n)) ?_ hh
  filter_upwards [h] with n hn
  exact bias_bound n (u n) hn

theorem terminal_limit (h : Matches r) :
    Tendsto (fun n => (trial n (r n)).S (M n)) atTop (𝓝 0) := by
  have hh := (u.bias_limit h).mul (u.V_limit.const_mul 2)
  rw [zero_mul] at hh
  exact squeeze_zero (fun n => sM_pos n (u n)) (fun n => remainder_bound n (u n)) hh

theorem prepared (h : Matches r) : ∀ᶠ n in atTop,
    Prepared (trial n (r n)) (J n) (slope n (r n)) (M n) := by
  filter_upwards [h,u.lower,u.gap] with n hn hu hg
  exact ⟨J_pos n,M_eq n,(slope_bounds n (u n)).1.le,rfl,rfl,(p_pos n (u n)).le,
    (q_pos n (u n)).le,K_pos n,K_M n,sM_pos n (u n),hu,hg,hn⟩

end Family

end History

end Profile

end AcceleratedCubic.Excursion
