/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_3
import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

universe u

open scoped SupportFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_3.lean
Lemma 3.1.3 states the same support-function identity as Lemma 3.3. For two sets
`Q₁`, `Q₂` in a real inner-product space and a direction `x`, the support function of
`convexHull ℝ (Q₁ ∪ Q₂)` at `x` is the maximum of the two support functions at `x`.
The textbook `ℝⁿ` statement specializes the real inner-product space to
`EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.SupportFunction.support_function_primal_convexHull_union_apply :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q₁ Q₂ : Set E) (x : E),
    ξ[convexHull ℝ (Q₁ ∪ Q₂)] x = max (ξ[Q₁] x) (ξ[Q₂] x))
