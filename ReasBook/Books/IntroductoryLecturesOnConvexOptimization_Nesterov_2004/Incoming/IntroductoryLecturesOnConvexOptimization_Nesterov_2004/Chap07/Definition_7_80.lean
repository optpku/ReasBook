/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTop

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_80.lean
Definition 7.80. For a closed convex function `f` on `ℝⁿ`, the condition on `Q` is that the
ambient subdifferential of `f` is nonempty at every point of `Q`. The same pointwise condition
is defined for arbitrary `WithTop ℝ`-valued functions on real inner-product spaces. -/
#check (@_root_.WithTopConvexAnalysis.SubdifferentiableOn :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → Set V → Prop)

#check (@_root_.WithTopConvexAnalysis.SubdifferentiableOn.subdifferential_nonempty :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {Q : Set V},
    _root_.WithTopConvexAnalysis.SubdifferentiableOn f Q →
      ∀ {x : V}, x ∈ Q → (_root_.WithTopConvexAnalysis.subdifferential f x).Nonempty)
