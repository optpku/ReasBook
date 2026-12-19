/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_45

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_46.lean
Theorem 3.46 (quadratic-growth part). In a real normed space, if `StrongConvexOn Q μ f`
holds and `xStar` is a feasible minimizer of `f` on `Q`, then the quadratic-growth estimate
holds at every feasible point for any real modulus `μ`. The chapter import `Theorem_2_30`
exposes the checked declaration from `ReasLib.Analysis.Convex.StrongConvex.Seminorm`. -/
#check (@_root_.StrongConvexOn.quadratic_growth_of_isMinOn_of_mem :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOn Q μ f → ∀ {xStar : E}, xStar ∈ Q → IsMinOn f Q xStar →
      ∀ x : E, x ∈ Q → f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))

/- Theorem 3.46 (uniqueness part). For `μ > 0`, `StrongConvexOn.strictConvexOn` gives strict
convexity on `Q`, so any two feasible minimizers of `f` coincide. The chapter import
`Theorem_3_45` exposes the checked declaration from `ReasLib.Analysis.Convex.StrongConvex.Minimizer`. -/
#check (@_root_.StrongConvexOn.eq_of_isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} {μ : ℝ} {f : E → ℝ},
    StrongConvexOn Q μ f → 0 < μ → ∀ {xStar₁ xStar₂ : E},
      xStar₁ ∈ Q → IsMinOn f Q xStar₁ → xStar₂ ∈ Q → IsMinOn f Q xStar₂ → xStar₁ = xStar₂)
