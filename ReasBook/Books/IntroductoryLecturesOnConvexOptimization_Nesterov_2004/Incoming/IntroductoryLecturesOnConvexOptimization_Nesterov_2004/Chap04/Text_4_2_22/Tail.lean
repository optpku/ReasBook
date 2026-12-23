/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_22.Restart
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_24
import ReasLib.Optimization.Algorithms.AcceleratedCubic.Local

/-! # The unaccelerated cubic tail following the restart phase -/

noncomputable section

open scoped ConstrainedArgmin Gradient DegreeConditioning FunctionClasses

universe u

namespace NondegenerateCubic

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {f : E → ℝ} [f ∈ 𝓕₂₃] {xStar : E} {s : ℝ}


/-- Selecting the first step at each new point implements pure cubic
regularization with M = L₃, as in (4.2.33). -/
def pureStep (m : Family f s) (x : E) : E := m x 1

theorem pure_step_estimate (hmin : IsMinOn f Set.univ xStar) (m : Family f s) {x : E}
    (hr : (L[3](f) : ℝ) * ‖x - xStar‖ ≤ σ[2](f)) :
    ‖pureStep m x - xStar‖ ≤ (5 / 6 : ℝ) * ‖x - xStar‖ ∧
    ‖pureStep m x - xStar‖ ≤ (8 * (L[3](f) : ℝ) / σ[2](f)) *
      ‖x - xStar‖ * ‖x - xStar‖ := by
  obtain ⟨h₂, h₃⟩ := IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)
  let T := pureStep m x
  have hf := (m x).objective_mem
  have hL : 0 < (L[3](f) : ℝ) :=
    lt_of_lt_of_le (by positivity) (twice_sigma_le hmin hf)
  have hT : IsMinOn (cubicRegularizationQuadraticApproximation f (L[3](f) : ℝ) x)
      Set.univ T := (m x).x_one_isMinOn
  apply AcceleratedCubic.local_step h₂ hL (norm_nonneg _) (norm_nonneg _) hr
    (quadratic_growth hmin T)
  · have hcmp := hT (Set.mem_univ xStar)
    change cubicRegularizationQuadraticApproximation f (L[3](f) : ℝ) x T ≤
      cubicRegularizationQuadraticApproximation f (L[3](f) : ℝ) x xStar at hcmp
    rw [cubicRegularizationQuadraticApproximation_apply,
      cubicRegularizationQuadraticApproximation_apply] at hcmp
    have ht := (abs_le.mp
      (HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le hf x T)).2
    have hs := (abs_le.mp
      (HasLipschitzContinuousHessian.secondOrderTaylorModel_error_le hf x xStar)).1
    rw [norm_sub_rev x xStar]
    linarith only [hcmp, ht, hs]
  · have hg := gradient_norm_le_of_isMinOn_cubicRegularizationQuadraticApproximation
      (hf.toHessianLipschitzOn isOpen_univ convex_univ)
      hL.le hT (Set.mem_univ x) (Set.mem_univ T)
    have hd : ‖T - x‖ ≤ ‖T - xStar‖ + ‖x - xStar‖ := by
      simpa [norm_sub_rev xStar x] using norm_sub_le_norm_sub_add_norm_sub T xStar x
    linarith only [dist_le_gradient hmin hf T, hg,
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hd 2) hL.le]

/-- Convergence and quadratic recurrence hold from the switching point onward. -/
theorem pure_tail (hmin : IsMinOn f Set.univ xStar) (m : Family f s) {x : E}
    (hr : (L[3](f) : ℝ) * ‖x - xStar‖ ≤ σ[2](f)) :
    HasQuadraticConvergenceFrom (fun n => (pureStep m)^[n] x) xStar 0 := by
  obtain ⟨h₂, h₃⟩ := IsInFunctionClassF23.sigma_pos (inferInstance : f ∈ 𝓕₂₃)
  have hL : 0 < (L[3](f) : ℝ) :=
    lt_of_lt_of_le (by positivity) (twice_sigma_le hmin (m x).objective_mem)
  let e (n : ℕ) := ‖(pureStep m)^[n] x - xStar‖
  have hh := AcceleratedCubic.local_tail (e := e) hL (fun _ => norm_nonneg _) hr
    (by
      intro n hn
      unfold e
      rw [Function.iterate_succ_apply']
      exact pure_step_estimate hmin m hn)
  exact ⟨8 * (L[3](f) : ℝ) / σ[2](f), by positivity,
    tendsto_iff_norm_sub_tendsto_zero.mpr hh.1, le_rfl,
    fun n _ => by simpa only [Nat.sub_zero, e] using hh.2 n⟩

end NondegenerateCubic
