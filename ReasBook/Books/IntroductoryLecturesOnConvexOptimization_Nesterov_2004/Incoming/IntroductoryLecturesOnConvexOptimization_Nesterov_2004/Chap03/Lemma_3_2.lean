/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.WithTopFunction

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_2.lean
Lemma 3.2 generalizes from ℝⁿ to an arbitrary real module with a topology. The
constrained epigraph over Q₁ is the intersection of the epigraph over Q with the
base cylinder Q₁ × ℝ. Closedness and convexity follow from the corresponding
properties of products and intersections. The hypotheses allow infinite function
values on Q. The related ClosedConvexOn.restrict theorem additionally assumes
that Q is contained in the effective domain. -/
#check (_root_.isClosed_convex_constrainedEpigraph_restrict :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q Q₁ : Set X} {f : X → WithTop ℝ}
    (hf_closed : IsClosed (constrainedEpigraph Q f))
    (hf_convex : Convex ℝ (constrainedEpigraph Q f))
    (hQ₁_subset : Q₁ ⊆ Q)
    (hQ₁_closed : IsClosed Q₁)
    (hQ₁_convex : Convex ℝ Q₁),
    IsClosed (constrainedEpigraph Q₁ f) ∧ Convex ℝ (constrainedEpigraph Q₁ f))
