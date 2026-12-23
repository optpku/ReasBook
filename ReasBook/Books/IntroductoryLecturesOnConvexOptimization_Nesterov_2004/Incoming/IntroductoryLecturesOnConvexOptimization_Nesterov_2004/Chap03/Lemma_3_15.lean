/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_7
import ReasLib.Analysis.Convex.Subdifferential.WithTopHomogeneity

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_15.lean
Lemma 3.15 describes the vector subdifferential of a real-valued, positively degree-one
homogeneous function through its pointwise `WithTop ℝ` lift. The affine lower-support
inequality gives the touching condition and identifies the subdifferential with the
corresponding subset of the origin subdifferential. The subdifferential and homogeneity
conventions are those of Definitions 3.1.5 and 3.1.7. The Euclidean formulation in
Lemma 3.1.15 adds a redundant convexity hypothesis.
-/
#check (_root_.subdifferential_eq_subdifferential_zero_of_posHomogeneous :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → ℝ} (_ : IsPositivelyHomogeneousOn 1 Set.univ f) (x : E),
    ∂ (fun y ↦ (f y : WithTop ℝ))(x) =
      ∂ (fun y ↦ (f y : WithTop ℝ))(0) ∩ {g | inner ℝ g x = f x})
