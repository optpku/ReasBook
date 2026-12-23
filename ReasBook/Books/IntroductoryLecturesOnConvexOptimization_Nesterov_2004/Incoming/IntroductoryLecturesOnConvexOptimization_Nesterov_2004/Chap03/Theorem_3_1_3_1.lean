/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_7
import ReasLib.Analysis.Convex.Lipschitz.WithTop

open scoped WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_3_1.lean
Theorem 3.1.3.1 gives a centered local `ℓ₁` estimate for the finite real part of a convex
`WithTop ℝ`-valued function at an interior point of its effective domain. The open `ℓ₁` ball
stays inside the domain. The estimate follows from local Lipschitz regularity on a metric
ball and the comparison of the Euclidean norm with the coordinate `ℓ₁` seminorm. The
bounded-image consequence is recorded separately in Theorem 3.13.
-/
#check (_root_.ConvexOn.exists_l1_ball_abs_sub_le :
  ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → WithTop ℝ},
    ConvexOn ℝ (dom f) (withTopRealPart f) →
    ∀ {x₀ : EuclideanSpace ℝ (Fin n)}, x₀ ∈ interior (dom f) →
    ∃ ε > 0, ∃ L > 0,
      (EuclideanSpace.l1Seminorm n).ball x₀ ε ⊆ dom f ∧
        ∀ ⦃y : EuclideanSpace ℝ (Fin n)⦄, y ∈ (EuclideanSpace.l1Seminorm n).ball x₀ ε →
          |withTopRealPart f y - withTopRealPart f x₀| ≤
            L * EuclideanSpace.l1Seminorm n (y - x₀))
