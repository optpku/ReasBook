/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_45

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_2_3.lean
Corollary 3.2.3 (quadratic-growth part). In a real normed space, an objective `f` that is
`μ`-strongly convex on the feasible set `Q` satisfies the constrained quadratic-growth
bound at each feasible minimizer. The chapter import `Theorem_2_30` exposes the result from
`ReasLib.Analysis.Convex.StrongConvex.Seminorm` and also checks its whole-space specialization. -/
#check (@_root_.StrongConvexOn.quadratic_growth_of_isMinOn_of_mem :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOn Q μ f → ∀ {xStar : E}, xStar ∈ Q → IsMinOn f Q xStar →
      ∀ x : E, x ∈ Q → f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))

/- Corollary 3.2.3 (uniqueness part). When `μ > 0`, `StrongConvexOn.strictConvexOn` and
`StrictConvexOn.eq_of_isMinOn` give uniqueness of a feasible minimizer. The chapter import
`Theorem_3_45` exposes this result from `ReasLib.Analysis.Convex.StrongConvex.Minimizer`. -/
#check (@_root_.StrongConvexOn.eq_of_isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {Q : Set E} {μ : ℝ} {f : E → ℝ},
    StrongConvexOn Q μ f → 0 < μ → ∀ {xStar₁ xStar₂ : E},
      xStar₁ ∈ Q → IsMinOn f Q xStar₁ → xStar₂ ∈ Q → IsMinOn f Q xStar₂ → xStar₁ = xStar₂)
