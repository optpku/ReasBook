/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.Intersection

universe u

open scoped SupportFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_22.lean
Theorem 3.1.22. For two bounded convex sets with nonempty interior intersection,
the support function of their intersection at `x` is the minimum over all `y` of
`ξ[Q₁] (x + y) + ξ[Q₂] (-y)`. The textbook's ℝⁿ is the Euclidean specialization
of the finite-dimensional real inner-product space in this formulation.
The proof passes to compact convex closures using closure invariance and common interior.
An interior ball gives coercivity and attainment for the translated sum. At a minimizer,
the active support faces intersect, and a common maximizing point yields the support value
of the intersection.
-/
#check (@_root_.SupportFunction.support_function_primal_inter_isLeast_add :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q₁ Q₂ : Set E},
    Bornology.IsBounded Q₁ → Convex ℝ Q₁ → Bornology.IsBounded Q₂ → Convex ℝ Q₂ →
    (interior (Q₁ ∩ Q₂)).Nonempty → ∀ x : E,
      IsLeast (Set.range fun y : E ↦ ξ[Q₁] (x + y) + ξ[Q₂] (-y)) (ξ[Q₁ ∩ Q₂] x))
