/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 362–363.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_4.Core

open SelfConcordantPathFollowingProcess

namespace SelfConcordantPathFollowingSegment

theorem entry_parameters {τ : ℝ} (ht : 0 < τ) (hu : τ ≤ 0.23) :
    0 < pathFollowingCenteringBeta τ ∧ pathFollowingCenteringBeta τ ≤ 0.08 ∧
      0 < pathFollowingGammaRadius τ * pathFollowingKappa τ := by
  have hβ : 0 < pathFollowingCenteringBeta τ := by
    unfold pathFollowingCenteringBeta
    positivity
  have h₁ : τ / (1 + τ + τ ^ 2) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg τ]
  have he : 3 * pathFollowingCenteringBeta τ < τ := by
    have h₃ : 3 * τ * (1 + τ + τ / (1 + τ + τ ^ 2)) < 1 := by
      calc
        _ ≤ 3 * 0.23 * (1 + 0.23 + (1 : ℝ) / 5) := by gcongr
        _ < 1 := by norm_num
    unfold pathFollowingCenteringBeta
    linarith only [mul_lt_mul_of_pos_left h₃ ht]
  refine ⟨hβ, by linarith, mul_pos ?_ ?_⟩
  · unfold pathFollowingGammaRadius
    linarith
  · unfold pathFollowingKappa
    exact div_pos (mul_pos (by linarith) (by positivity)) (by positivity)

/-- The loss allowed by the approximate center is strictly smaller than
the margin between the threshold and the half-decrement lower bound. -/
theorem entry_margin {β : ℝ} (hb : 0 < β) (hb' : β ≤ 0.08) :
    let v := (1 - β) * (1 - 2 * β) / 2
    0 < v - Real.log (1 + v) ∧
      v - Real.log (1 + v) + (-β - Real.log (1 - β)) <
        1 / 2 - Real.log (1 + 1 / 2) := by
  let v := (1 - β) * (1 - 2 * β) / 2
  have hv : 1 / 3 ≤ v := by unfold v; nlinarith [sq_nonneg β]
  have hp : 0 < v := by linarith
  have hu : v + β ≤ 1 / 2 := by unfold v; nlinarith
  have hlog := Real.log_le_sub_one_of_pos
    (by positivity : 0 < (1 + 1 / 2) / (1 + v))
  rw [Real.log_div (by positivity) (by positivity)] at hlog
  have hsmall : -β - Real.log (1 - β) ≤ β ^ 2 := by
    refine (omegaStarUpperBoundRaw hb.le (by linarith)).trans ?_
    exact div_le_self (sq_nonneg _) (by linarith)
  have he : (1 + 1 / 2) / (1 + v) ≤ 1 + 3 / 4 * (1 / 2 - v) := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hv) (show 0 ≤ 1 / 2 - v by linarith)]
  change 0 < v - Real.log (1 + v) ∧ v - Real.log (1 + v) + _ < _
  constructor
  · linarith [Real.log_lt_sub_one_of_pos (by positivity : 0 < 1 + v) (by linarith)]
  · nlinarith

theorem time_threshold {t c P A D n : ℝ} (hc : 0 < c) (hP : 0 < P)
    (ha : 0 < A) (hd : 0 < D) (ht : t ≤ Real.exp (-(A * n ^ 2 / D)))
    (hn : Real.sqrt (D / A * Real.log (P / c)) ≤ n) :
    t ≤ c / P := by
  have hsq : D / A * Real.log (P / c) ≤ n ^ 2 :=
    by
      rcases le_total 0 (D / A * Real.log (P / c)) with h|h
      · exact (Real.sq_sqrt h).symm.le.trans (pow_le_pow_left₀ (Real.sqrt_nonneg _) hn _)
      · exact h.trans (sq_nonneg _)
  rw [div_mul_eq_mul_div, div_le_iff₀ ha] at hsq
  have he : Real.log (P / c) ≤ A * n ^ 2 / D := by
    rw [le_div_iff₀ hd]
    linarith only [hsq]
  refine ht.trans ((Real.exp_le_exp.mpr (neg_le_neg he)).trans_eq ?_)
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]

end SelfConcordantPathFollowingSegment
