/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.GradientDescent.GradientNormRate
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_23
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Algorithm_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_15
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_5

open scoped Gradient SmoothConvex MinGradientNormAlongIterates

universe u

/-- A whole-space minimizer realizes the greatest lower bound of the objective's range. -/
theorem ConvexC1SeminormSmooth.objective_value_isGLB_of_isMinOn
    {E : Type u} {f : E → ℝ} {xStar : E} (hxStar : IsMinOn f Set.univ xStar) :
    IsGLB (Set.range f) (f xStar) := by
  rw [← Set.image_univ]
  exact IsMinOn.isGLB (Set.mem_univ xStar) hxStar

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_25.lean
Theorem 2.25 bounds the least gradient norm on the inclusive reciprocal-step window.
For positive L, sufficient decrease on a restarted window and objective-gap decay at its
midpoint give the denominator below. For L = 0 the gradient agrees everywhere with the
zero gradient at the minimizer. -/
#check (_root_.GradientDescent.min_gradient_norm_le_inv_step_rate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L : NNReal} {f : E → ℝ}
    (hconv : ConvexOn ℝ Set.univ f)
    (hgrad : ∀ x : E, HasGradientAt f (∇ f x) x)
    (hgrad_lipschitz : LipschitzWith L (∇ f))
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E) {T : ℕ} (hT : 3 ≤ T),
    g[f; gradientMethod (fun _ ↦ 1 / (L : ℝ)) f x0; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) / Real.sqrt ((T + 4 : ℝ) * (T + 6 : ℝ)))

/- The norm-seminorm smooth convex class supplies the intrinsic hypotheses in finite dimension,
including the Euclidean specialization. -/
#check (_root_.ConvexC1SeminormSmooth.min_gradient_norm_le_inv_step_rate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {L : NNReal} {f : E → ℝ}
    (hf : f ∈ 𝓕[L, normSeminorm ℝ E]¹¹)
    (xStar : E) (hxStar : IsMinOn f Set.univ xStar)
    (x0 : E) {T : ℕ} (hT : 3 ≤ T),
    g[f; gradientMethod (fun _ ↦ 1 / (L : ℝ)) f x0; 0, T | Nat.zero_le T] ≤
      (4 * (L : ℝ) * ‖x0 - xStar‖) / Real.sqrt ((T + 4 : ℝ) * (T + 6 : ℝ)))
