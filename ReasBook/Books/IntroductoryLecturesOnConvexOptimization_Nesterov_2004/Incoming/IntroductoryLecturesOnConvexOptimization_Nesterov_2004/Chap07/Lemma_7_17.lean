/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.SupportFunction.Subdifferential

open scoped WithTopConvexAnalysis
open SupportFunction (support_function_primal)

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- For a nonempty bounded set, the extended-real support function is finite everywhere.
Its pointwise `EReal.toReal` view is positively homogeneous of degree one on the whole space. -/
#check (_root_.SupportFunction.support_function_toReal_posHomogeneous :
  ∀ (S : Set E) (hS_nonempty : S.Nonempty) (_hS_bounded : Bornology.IsBounded S),
    IsPositivelyHomogeneousOn 1 Set.univ (fun x ↦ (support_function_primal S x).toReal))

/- Central symmetry makes the real-valued support function even. -/
#check (_root_.SupportFunction.support_function_toReal_even :
  ∀ (S : Set E) (hS_centrallySymmetric : ∀ ⦃s : E⦄, s ∈ S → -s ∈ S) (z : E),
    (support_function_primal S (-z)).toReal = (support_function_primal S z).toReal)

/- A whole-space subgradient at `x` is also a subgradient at the origin and its pairing
with `x` equals the support value there. -/
#check (_root_.SupportFunction.support_function_toReal_subgrad_touch :
  ∀ (S : Set E) (hS_nonempty : S.Nonempty) (hS_bounded : Bornology.IsBounded S) {x g : E},
    g ∈ ∂[Set.univ] (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(x) →
      g ∈ ∂ (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(0) ∧
        inner ℝ g x = (support_function_primal S x).toReal)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Lemma_7_17.lean
The real-valued support function of a nonempty bounded centrally symmetric set is strictly
positive on the whole space in the sense of Definition 7.81. The conclusion below unfolds
that definition. Closedness is redundant because support functions depend only on the closed
convex hull. The argument evaluates the origin subgradient inequality at `-y`, uses evenness
to read it at `y`, and cancels the terms at `x` by the touching identity. -/
#check (_root_.SupportFunction.support_function_toReal_pairwise_nonneg :
  ∀ (S : Set E) (hS_nonempty : S.Nonempty) (hS_bounded : Bornology.IsBounded S)
    (hS_centrallySymmetric : ∀ ⦃s : E⦄, s ∈ S → -s ∈ S)
    ⦃x y g : E⦄, x ∈ Set.univ → y ∈ Set.univ →
      g ∈ ∂[Set.univ] (fun z ↦ ((support_function_primal S z).toReal : WithTop ℝ))(x) →
      0 ≤ (support_function_primal S y).toReal + (support_function_primal S x).toReal +
        inner ℝ g (y - x))
