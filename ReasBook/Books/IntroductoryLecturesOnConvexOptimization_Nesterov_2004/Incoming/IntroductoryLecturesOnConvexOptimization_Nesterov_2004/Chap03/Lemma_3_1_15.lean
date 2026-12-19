/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_15

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_15.lean
Lemma 3.1.15 describes the vector subdifferential of a real-valued function `f` that is
positively homogeneous of degree one on a real inner-product space. The subdifferential
of the pointwise `WithTop ℝ` lift at `x` consists exactly of the vectors `g` in the
origin subdifferential that satisfy the touching condition `inner ℝ g x = f x`.
The extended-valued subgradient and positive homogeneity follow the conventions of
Definitions 3.1.5 and 3.1.7. The convexity hypothesis in the source formulation is redundant.
-/
#check (_root_.subdifferential_eq_subdifferential_zero_of_posHomogeneous :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (_ : IsPositivelyHomogeneousOn 1 Set.univ f) (x : E),
    WithTopConvexAnalysis.subdifferential (fun y ↦ (f y : WithTop ℝ)) x =
      WithTopConvexAnalysis.subdifferential (fun y ↦ (f y : WithTop ℝ)) 0 ∩
        {g | inner ℝ g x = f x})
