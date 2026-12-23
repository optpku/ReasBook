/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_3
import ReasLib.Optimization.Optimality.CompositeLinearizationGap

open scoped Gradient TotalVariationNotation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_59.lean
Definition 6.59 defines the total variation `δ(x)` of the linear model at a feasible point
`x ∈ Q` as the supremum over `y ∈ Q` of `⟪∇ f(x), x - y⟫ + Ψ(x) - Ψ(y)`.
The `EReal` supremum allows the expression to be unbounded above. When the supremum is finite
and attained, as in the textbook setting, it is a maximum.
-/
#check (@_root_.linearModelTotalVariation :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (Q : Set E) → (E → ℝ) → (E → ℝ) → Q → EReal)

#check (@_root_.linearModelTotalVariationReal :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (Q : Set E) → (E → ℝ) → (E → ℝ) → Q → ℝ)

#check (@_root_.linearModelTotalVariation_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Q : Set E) (f Ψ : E → ℝ) (x : Q),
    δ[Q, f, Ψ](x) =
      sSup
        ((fun y : E ↦
            ((inner ℝ (∇ f x) ((x : E) - y) + Ψ x - Ψ y : ℝ) : EReal)) '' Q))

#check (@_root_.linearModelTotalVariationReal_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (Q : Set E) (f Ψ : E → ℝ) (x : Q),
    linearModelTotalVariationReal Q f Ψ x = (δ[Q, f, Ψ](x)).toReal)
