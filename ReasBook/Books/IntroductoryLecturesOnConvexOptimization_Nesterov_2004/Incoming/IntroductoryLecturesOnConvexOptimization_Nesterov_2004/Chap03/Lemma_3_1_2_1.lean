/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_2_1.lean
In a real inner-product space, the extended-real support function of the convex hull of
`Q₁ ∪ Q₂` is the pointwise maximum of the support functions of `Q₁` and `Q₂`.
The textbook formula on `ℝⁿ` is the specialization to `EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.SupportFunction.support_function_primal_convexHull_union_apply :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q₁ Q₂ : Set E) (x : E),
    SupportFunction.support_function_primal (convexHull ℝ (Q₁ ∪ Q₂)) x =
      max (SupportFunction.support_function_primal Q₁ x)
        (SupportFunction.support_function_primal Q₂ x))
