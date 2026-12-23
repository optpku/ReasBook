/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_4_8
import ReasLib.Geometry.Manifold.Taylor

universe u v

open scoped Manifold

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Proposition_4_4_5.lean
Proposition 4.4.5 bounds the first-order Taylor remainder of the smooth residual map
of a nonlinear equation problem whose Jacobian is Lipschitz on the convex feasible set.
-/
#check (_root_.ContMDiffMap.jacobian_lipschitz_taylor_remainder_le :
  ∀ {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (problem : C^⊤⟮𝓘(ℝ, E), E; 𝓘(ℝ, F), F⟯)
    {𝓕 : Set E} {L : NNReal},
    Convex ℝ 𝓕 →
    LipschitzOnWith L (fderiv ℝ problem) 𝓕 →
    ∀ (x y : E), x ∈ 𝓕 → y ∈ 𝓕 →
    ‖problem y - problem x - fderiv ℝ problem x (y - x)‖ ≤
      ((L : ℝ) / 2) * ‖y - x‖ ^ (2 : ℕ))
