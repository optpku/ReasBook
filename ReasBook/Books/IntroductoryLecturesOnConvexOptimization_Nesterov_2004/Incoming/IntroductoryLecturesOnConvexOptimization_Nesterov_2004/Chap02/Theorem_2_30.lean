/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_14
import ReasLib.Analysis.Convex.StrongConvex.Seminorm

universe u

/- Theorem 2.30 specializes the feasible-set quadratic growth bound to the whole real normed
space. For positive modulus, the bound follows from the estimate for strong convexity with
respect to a seminorm by taking the ambient norm. For nonpositive modulus, minimality suffices
because the quadratic term is nonpositive. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_30.lean: Theorem 2.30. -/
#check (@_root_.StrongConvexOn.quadratic_growth_of_isMinOn :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {f : E → ℝ},
    StrongConvexOn Set.univ μ f → ∀ {xStar : E}, IsMinOn f Set.univ xStar →
      ∀ x : E, f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))

#check (@_root_.StrongConvexOn.quadratic_growth_of_isMinOn_of_mem :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : ℝ} {Q : Set E} {f : E → ℝ},
    StrongConvexOn Q μ f → ∀ {xStar : E}, xStar ∈ Q → IsMinOn f Q xStar →
      ∀ x : E, x ∈ Q → f x ≥ f xStar + (μ / 2) * ‖x - xStar‖ ^ (2 : ℕ))
