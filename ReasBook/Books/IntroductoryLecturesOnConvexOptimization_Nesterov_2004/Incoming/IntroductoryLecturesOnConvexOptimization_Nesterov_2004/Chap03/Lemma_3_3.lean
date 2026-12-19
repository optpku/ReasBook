/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

universe u

noncomputable section

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped SupportFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_3.lean
Lemma 3.3: in a real inner-product space, the support function of the convex hull of
`Q₁ ∪ Q₂` is the pointwise maximum of the support functions of `Q₁` and `Q₂`. The textbook
`ℝⁿ` statement is the specialization `E = EuclideanSpace ℝ (Fin n)`.

Convex-hull invariance reduces the formula to the support of the union. Evaluating that support
as a supremum of pairings reduces the union to a maximum by `sSup_union`.
-/
#check (_root_.SupportFunction.support_function_primal_convexHull_union_apply :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q₁ Q₂ : Set E) (x : E),
    ξ[convexHull ℝ (Q₁ ∪ Q₂)] x = max (ξ[Q₁] x) (ξ[Q₂] x))

/-- The pointwise maximum formula for the convex hull of a union in the textbook notation. -/
theorem supportFunction_convexHull_union_eq_max
    (Q₁ Q₂ : Set E) (x : E) :
    ξ[convexHull ℝ (Q₁ ∪ Q₂)] x = max (ξ[Q₁] x) (ξ[Q₂] x) :=
  SupportFunction.support_function_primal_convexHull_union_apply Q₁ Q₂ x

end
