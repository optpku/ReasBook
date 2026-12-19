/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import ReasLib.Analysis.Convex.Perspective

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Remark_3_1_2_3.lean
In the textbook case, take `E = ℝⁿ`. The perspective is `τ * f (τ⁻¹ • x)` when
`τ > 0` and zero for nonpositive `τ`. Its cone consists of the positive first-coordinate
pairs and the origin. For positive scaling, the normalized point is unchanged because
`(c * τ)⁻¹ • (c • x) = τ⁻¹ • x`. Zero scaling sends the input to the origin.
Convexity follows by applying convexity of `f` to the normalized points with weights
proportional to the convex weights times the respective first coordinates.
-/
#check (_root_.perspectiveTransform_posHomogeneous_and_convexOn :
  ∀ {E : Type u} [AddCommMonoid E] [Module ℝ E] {f : E → ℝ},
    ConvexOn ℝ Set.univ f →
      IsPositivelyHomogeneousOn 1 (perspectiveCone E) (perspectiveTransform f) ∧
        ConvexOn ℝ (perspectiveCone E) (perspectiveTransform f))
