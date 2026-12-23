/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import ReasLib.Analysis.Convex.Optimality

open scoped Gradient

universe u

/- A feasible point minimizes a convex function on `Q` exactly when every feasible displacement
has nonnegative pairing with an ambient gradient witness at that point. Necessity follows from
the derivative along feasible segments, and sufficiency follows from the tangent-plane lower
bound. -/
#check (_root_.ConvexOn.isMinOn_iff_variational_inequality_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ} {xStar g : E},
    ConvexOn ℝ Q f → xStar ∈ Q → HasGradientAt f g xStar →
      (IsMinOn f Q xStar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ g (x - xStar)))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_29.lean
Theorem 2.29: for a convex function `f` on `Q` that is differentiable at the feasible point
`xStar`, constrained optimality at `xStar` is equivalent to the variational inequality
`⟪∇ f xStar, x - xStar⟫ ≥ 0` for every `x ∈ Q`. The differentiability hypothesis supplies the
canonical gradient witness via `DifferentiableAt.hasGradientAt`. -/
#check (_root_.ConvexOn.isMinOn_iff_gradient_variational_inequality :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f : E → ℝ} {xStar : E},
    ConvexOn ℝ Q f → xStar ∈ Q → DifferentiableAt ℝ f xStar →
      (IsMinOn f Q xStar ↔ ∀ x ∈ Q, 0 ≤ inner ℝ (∇ f xStar) (x - xStar)))
