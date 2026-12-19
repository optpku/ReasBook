/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_6

open scoped WithTopConvexAnalysis

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_1_8.lean
Corollary 3.1.8. For a `WithTop ℝ`-valued objective `f` on Euclidean space, nonemptiness
of `constrainedSubdifferential Q f x` at every point `x ∈ Q` implies that the real
representative `withTopRealPart f` is lower semicontinuous on `Q` and, when `Q` is convex,
convex on `Q`. The two results hold in any real inner-product space. -/
#check (@_root_.convexOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    Convex ℝ Q → (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → ConvexOn ℝ Q (withTopRealPart f))

#check (@_root_.lowerSemicontinuousOn_of_constrainedSubdifferential_nonempty :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (f : E → WithTop ℝ),
    (∀ x ∈ Q, (∂[Q] f(x)).Nonempty) → LowerSemicontinuousOn (withTopRealPart f) Q)
