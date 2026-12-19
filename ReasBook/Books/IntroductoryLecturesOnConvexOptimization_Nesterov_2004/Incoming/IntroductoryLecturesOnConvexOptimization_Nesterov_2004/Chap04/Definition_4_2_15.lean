/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.FirstOrderNondegeneracy

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_2_15.lean
Definition 4.2.15 concerns unconstrained smooth minimization. The chosen solution
`xStar` globally minimizes `f` (`IsMinOn f Set.univ xStar`). Away from `xStar`,
differentiability ensures that the canonical vector `∇ f x` is the gradient in the
sense of `HasGradientAt`, as in Definition 4.2.2. A single positive scalar `τ` is
a lower bound at every such point for
`α(x) = ⟪∇ f(x), x - xStar⟫ / (‖∇ f(x)‖ * ‖x - xStar‖)`.
The coefficient equation and the threshold's positivity and pointwise bound
are available through the accompanying declarations. -/
#check (@_root_.IsFirstOrderNondegenerate :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → Prop)
