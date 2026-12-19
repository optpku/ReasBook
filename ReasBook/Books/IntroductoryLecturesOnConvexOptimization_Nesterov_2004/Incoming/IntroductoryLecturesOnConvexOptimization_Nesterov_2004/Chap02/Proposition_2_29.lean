/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_2_6
import ReasLib.Analysis.Convergence.GeometricRate

section

variable {κ tStar : ℝ} {t : ℕ → ℝ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Proposition_2_29.lean -/
/-- If the residual sequence satisfies `t^* - t_{n + 1} ≤ (t^* - t_n) / (2 (1 - κ))` at every
step, `1 < 2 * (1 - κ)`, and `ε > 0`, then each index `n ≥ N(ε)` satisfies
`t^* - t_n ≤ (1 - κ) ε`, where `N(ε)` is the displayed logarithmic threshold. -/
-- The recurrence gives the geometric bound
-- `tStar - t n ≤ (tStar - t 0) * ((2 * (1 - κ))⁻¹)^n`.
-- The logarithmic threshold theorem for this bound applies for either sign of the initial
-- residual. The base bound already implies `1 - κ > 0`, which makes the target positive.
theorem constrainedMinimization_residual_le_of_logThreshold_le
    {ε : ℝ} (hκ_contract : 1 < 2 * (1 - κ)) (hε : 0 < ε)
    (hstep :
      ∀ n : ℕ, tStar - t (n + 1) ≤ (tStar - t n) / (2 * (1 - κ)))
    {n : ℕ}
    (hn :
      Real.log ((tStar - t 0) / ((1 - κ) * ε)) / Real.log (2 * (1 - κ)) ≤ (n : ℝ)) :
    tStar - t n ≤ (1 - κ) * ε := by
  have htarget_pos : 0 < (1 - κ) * ε := mul_pos (by linarith) hε
  exact HasGeometricRateOfConvergence.le_target_of_div_step_of_logThreshold_le
    (r := fun k ↦ tStar - t k) hκ_contract htarget_pos hstep
    (by simpa only [Real.logb] using hn)

/-- Under the residual contraction and positive accuracy assumptions, the natural ceiling of
the logarithmic threshold is an iteration index at which the residual is at most
`(1 - κ) ε`. -/
theorem constrainedMinimization_residual_le_at_natCeil_logThreshold
    {ε : ℝ} (hκ_contract : 1 < 2 * (1 - κ)) (hε : 0 < ε)
    (hstep :
      ∀ n : ℕ, tStar - t (n + 1) ≤ (tStar - t n) / (2 * (1 - κ))) :
    tStar -
        t ⌈Real.log ((tStar - t 0) / ((1 - κ) * ε)) / Real.log (2 * (1 - κ))⌉₊ ≤
      (1 - κ) * ε := by
  have htarget_pos : 0 < (1 - κ) * ε := mul_pos (by linarith) hε
  simpa only [Real.logb] using
    HasGeometricRateOfConvergence.le_target_at_natCeil_logThreshold_of_div_step
      (r := fun k ↦ tStar - t k) hκ_contract htarget_pos hstep

/- The residual contraction gives a geometric rate with base `2 * (1 - κ)`. -/
#check (_root_.HasGeometricRateOfConvergence.of_div_step
    (r := fun n ↦ tStar - t n) (b := 2 * (1 - κ)) :
  1 < 2 * (1 - κ) →
    (∀ n : ℕ, tStar - t (n + 1) ≤ (tStar - t n) / (2 * (1 - κ))) →
    HasGeometricRateOfConvergence (fun n ↦ tStar - t n) (1 - (2 * (1 - κ))⁻¹) (tStar - t 0))

end
