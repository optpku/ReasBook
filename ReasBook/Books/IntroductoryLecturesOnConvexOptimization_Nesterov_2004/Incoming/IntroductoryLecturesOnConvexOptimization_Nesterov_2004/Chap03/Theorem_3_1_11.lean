/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Topology.Neighborhood
import ReasLib.Analysis.Convex.Lipschitz

open scoped WithTopConvexAnalysis

universe u

variable {E : Type u}

section LocalLipschitz

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {C : Set E} {g : E → ℝ}

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_11.lean
A real-valued convex function on a subset of a finite-dimensional real normed space is locally
Lipschitz on the interior of that subset. For functions into ℝ ∪ {+∞}, the chapter applies
this result with the effective domain `dom f` and the finite-value representative
`withTopRealPart f`. -/
#check (_root_.ConvexOn.locallyLipschitzOn_interior :
  ConvexOn ℝ C g → LocallyLipschitzOn (interior C) g)

end LocalLipschitz

section ContainedBall

variable [PseudoMetricSpace E] {f : E → WithTop ℝ} {x0 : E}

/- An interior point of the effective domain has a positive-radius open ball contained in that
domain. Interior membership makes the domain a neighborhood, and the metric neighborhood basis
gives the ball. -/
#check (_root_.Metric.exists_ball_subset_of_mem_interior :
  x0 ∈ interior (dom f) → ∃ r > 0, Metric.ball x0 r ⊆ dom f)

end ContainedBall

section ConvexBalls

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {f : E → WithTop ℝ}

/- At an interior point of the effective domain, the finite-value representative is Lipschitz on
a positive-radius open ball contained in the domain. Local Lipschitz continuity gives a relative
neighborhood in the interior, which can be shrunk to such a ball. -/
#check (_root_.ConvexOn.exists_lipschitzOnWith_ball :
  ConvexOn ℝ (dom f) (withTopRealPart f) → ∀ {x0 : E}, x0 ∈ interior (dom f) →
    ∃ r > 0, Metric.ball x0 r ⊆ dom f ∧
      ∃ K : NNReal, LipschitzOnWith K (withTopRealPart f) (Metric.ball x0 r))

/- On a positive-radius open ball contained in the effective domain around an interior point,
the finite-value representative has bounded image. A Lipschitz bound on the ball places its
image inside a closed ball centered at the representative's value at the original center. -/
#check (_root_.ConvexOn.exists_isBounded_image_ball :
  ConvexOn ℝ (dom f) (withTopRealPart f) → ∀ {x0 : E}, x0 ∈ interior (dom f) →
    ∃ r > 0, Metric.ball x0 r ⊆ dom f ∧
      Bornology.IsBounded (withTopRealPart f '' Metric.ball x0 r))

end ConvexBalls
