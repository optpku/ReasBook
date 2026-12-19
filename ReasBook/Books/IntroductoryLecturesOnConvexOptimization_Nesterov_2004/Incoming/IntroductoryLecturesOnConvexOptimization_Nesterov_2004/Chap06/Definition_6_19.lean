/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_19.lean
Definition 6.19. With `E₁ = E₂ = E`, `Q₁ = Q₂ = Q`, `d₁ = d₂ = d`, and `A = B`,
the smoothed subproblem `f_μ` specializes `smoothedPrimalObjective` to zero primal offset and
dual penalty `φ̂(u) = b u + B u u`. Its value at `x` is the real supremum over `Q` of
`B x u - μ * d u - b u - B u u`, which equals the textbook maximum when a feasible
maximizer exists.
-/
#check (_root_.primalFormSmoothedObjective :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ),
    E → ℝ)

#check (_root_.primalFormSmoothedObjective_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E),
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - (b u + B u u) - μ * d u) '' Q))

#check (_root_.primalFormSmoothedObjective_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (B : E →L[ℝ] StrongDual ℝ E) (Q : Set E) (b : StrongDual ℝ E) (d : E → ℝ) (μ : ℝ) (x : E),
    primalFormSmoothedObjective B Q b d μ x =
      sSup ((fun u : E ↦ B x u - μ * d u - b u - B u u) '' Q))
