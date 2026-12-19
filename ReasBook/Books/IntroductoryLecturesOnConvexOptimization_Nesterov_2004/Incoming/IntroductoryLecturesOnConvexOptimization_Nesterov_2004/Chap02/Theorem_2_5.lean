/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_4
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Lemma_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_2
import ReasLib.Analysis.Convex.GradientMonotonicity
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_6
import ReasLib.Analysis.Calculus.RightDirectionalDerivative
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.FirstOrderTaylorModel
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Theorem_1_4_13
import ReasLib.Analysis.Convex.SeminormSmooth

universe u

open scoped Gradient SmoothConvex

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Theorem_2_5.lean
The seven entries are whole-space smooth convexity followed by (2.1.9)–(2.1.14) in order.
Each gradient inequality includes ambient gradient witnesses. The final Jensen-gap criterion
uses only the values of the function.
-/
#check (_root_.convexC1SeminormSmooth_tfae :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [FiniteDimensional ℝ E] (p : Seminorm ℝ E) [Seminorm.IsNorm p]
    {L : NNReal}, 0 < L → ∀ f : E → ℝ,
    List.TFAE
      [ f ∈ 𝓕[L, p]¹¹
      , ((∀ x : E, HasGradientAt f (∇ f x) x) ∧
          smoothConvexTangentErrorBoundsOn p L (∇ f) Set.univ f)
      , ((∀ x : E, HasGradientAt f (∇ f x) x) ∧
          smoothConvexGradientQuadraticLowerBoundOn p L (∇ f) Set.univ f)
      , ((∀ x : E, HasGradientAt f (∇ f x) x) ∧
          smoothConvexCocoerciveGradientOn p L (∇ f) Set.univ)
      , smoothConvexMonotoneGradientBoundsWithGradientOn p L Set.univ f
      , ((∀ x : E, HasGradientAt f (∇ f x) x) ∧
          smoothConvexConvexCombinationGradientBoundOn p L (∇ f) Set.univ f)
      , smoothConvexConvexCombinationQuadraticBoundOn p L Set.univ f ])
