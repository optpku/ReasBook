/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_2.lean
Lemma 3.1.2. A `WithTop ℝ`-valued function that is closed and convex on `Q` remains
closed and convex on a closed convex subset `Q₁ ⊆ Q`. Finiteness on `Q₁` follows
from inclusion in `Q`, and the constrained epigraph over `Q₁` is the intersection
of the constrained epigraph over `Q` with the cylinder `Q₁ ×ˢ Set.univ`.
-/
#check (_root_.ClosedConvexOn.restrict :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} {Q Q₁ : Set X},
    ClosedConvexOn Q f → IsClosed Q₁ → Convex ℝ Q₁ → Q₁ ⊆ Q → ClosedConvexOn Q₁ f)
