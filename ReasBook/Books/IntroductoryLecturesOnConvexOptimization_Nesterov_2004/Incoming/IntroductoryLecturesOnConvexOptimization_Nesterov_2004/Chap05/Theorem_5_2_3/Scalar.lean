/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

/-
Released under Apache 2.0 license as described in the file LICENSE.
Mathematical reference: Y. Nesterov, Lectures on Convex Optimization, pp. 360–362.
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Theorem_5_2_3.Core

/-! Scalar estimates for Theorem 5.2.3. The proof uses rational bounds
throughout the entire interval, including the endpoint 23/100. -/

namespace SelfConcordantPathFollowingProcess

theorem parameter_bounds {τ : ℝ} (h : 0 ≤ τ) (hu : τ ≤ 0.23) :
    let β := pathFollowingCenteringBeta τ
    0 ≤ β ∧ 3 * β ≤ τ ∧ 0 ≤ pathFollowingKappa τ ∧
      pathFollowingKappa τ ≤ (τ - 3 * β) / 2 := by
  let β := pathFollowingCenteringBeta τ
  have hb : 0 ≤ β := by unfold β pathFollowingCenteringBeta; positivity
  have h₁ : τ / (1 + τ + τ ^ 2) ≤ 1 / 5 := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg τ]
  have h₂ : 3 * β ≤ τ := by
    have h₃ : 3 * τ * (1 + τ + τ / (1 + τ + τ ^ 2)) ≤ 1 := by
      calc
        _ ≤ 3 * 0.23 * (1 + 0.23 + (1 : ℝ) / 5) := by gcongr
        _ ≤ 1 := by norm_num
    unfold β pathFollowingCenteringBeta
    linarith only [mul_le_mul_of_nonneg_left h₃ h]
  have hp : 0 ≤ τ - 3 * β := sub_nonneg.mpr h₂
  refine ⟨hb, h₂, ?_, ?_⟩
  · change 0 ≤ (τ - 3 * β) * (1 + β) / (2 * (1 + β + β ^ 2))
    positivity
  · change (τ - 3 * β) * (1 + β) / (2 * (1 + β + β ^ 2)) ≤ (τ - 3 * β) / 2
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg hp (sq_nonneg β)]

/-- The intermediate step uses the decrement at the updated time. -/
theorem step_bounds {d : ℝ} (hd : 0 ≤ d) (hu : d ≤ 0.23) :
    9 / 10 ≤ 1 / (1 + d ^ 2 / (1 + d)) ∧ 1 / (1 + d ^ 2 / (1 + d)) ≤ 1 := by
  constructor
  · rw [le_div_iff₀ (by positivity)]
    have h : d ^ 2 / (1 + d) ≤ 1 / 9 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  · rw [div_le_iff₀ (by positivity)]
    linarith [show 0 ≤ d ^ 2 / (1 + d) by positivity]

theorem omega_bound {r τ : ℝ} (hr : 0 ≤ r) (hrτ : r ≤ τ) (hu : τ ≤ 0.23) :
    -r - Real.log (1 - r) ≤ 3 / 20 * τ := by
  refine (omegaStarUpperBoundRaw hr (by linarith)).trans ?_
  rw [div_le_iff₀ (by linarith)]
  have h : 0 ≤ τ := hr.trans hrτ
  nlinarith [mul_le_mul_of_nonneg_left hrτ hr, mul_le_mul_of_nonneg_left hrτ h]

/-- With a = M λ and b = M t ‖g₀‖*, centering gives b ≤ a + β. -/
theorem drop_bound {a b τ α : ℝ} (h : 0 ≤ τ) (hu : τ ≤ 0.23)
    (ha : 1 / 2 ≤ a) (hb : b ≤ a + pathFollowingCenteringBeta τ)
    (hα : 9 / 10 ≤ α) :
    pathFollowingKappa τ * b + 3 / 20 * τ ≤ α * (a * (τ - 2 * pathFollowingCenteringBeta τ)) := by
  let β := pathFollowingCenteringBeta τ
  obtain ⟨h₀, h₁, hk, hk'⟩ := parameter_bounds h hu
  have hβ : β ≤ 1 / 10 := by unfold β; linarith
  have h₂ : 0 ≤ τ - 3 * β := sub_nonneg.mpr h₁
  have h₃ : 0 ≤ τ - 2 * β := by unfold β; linarith
  have h₄ : 0 ≤ a := by linarith
  have h₅ : b ≤ (6 / 5) * a := by change b ≤ a + β at hb; linarith
  calc
    _ ≤ (τ - 3 * β) / 2 * (6 / 5 * a) + 3 / 20 * τ * (2 * a) := by
      apply add_le_add
      · exact (mul_le_mul_of_nonneg_left h₅ hk).trans
          (mul_le_mul_of_nonneg_right hk' (by positivity))
      · exact le_mul_of_one_le_right (by positivity) (by linarith)
    _ = 9 / 10 * (a * (τ - 2 * β)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hα (mul_nonneg h₄ h₃)

end SelfConcordantPathFollowingProcess
