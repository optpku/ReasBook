/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_59
import ReasLib.Optimization.Optimality.CompositeLinearizationGap

open scoped Gradient TotalVariationNotation

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Text_6_4_1_Total_Variation_as_a_First_Order_Optimality_Measure.lean
Text 6.4.1 uses the total variation of the linear model as a first-order optimality measure.
At a feasible point `x`, convexity and the within-set gradient witness for `f` bound the
composite objective gap by the affine model gap evaluated at the feasible minimizer `xStar`.
This comparison point contributes to the extended-real supremum, which may be infinite.
The minimizer property gives nonnegativity of the objective gap in ℝ. -/
#check (_root_.ReasLib.Optimization.Optimality.linearModelTotalVariation_ge_objectiveGap_and_nonneg :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f Ψ : E → ℝ},
    ConvexOn ℝ Q f → ∀ (x xStar : Q),
    HasGradientWithinAt f (∇ f x) Q x →
    IsMinOn (fun y : Q ↦ f y + Ψ y) Set.univ xStar →
    δ[Q, f, Ψ](x) ≥ (((f x + Ψ x) - (f xStar + Ψ xStar) : ℝ) : EReal) ∧
      0 ≤ (f x + Ψ x) - (f xStar + Ψ xStar))
