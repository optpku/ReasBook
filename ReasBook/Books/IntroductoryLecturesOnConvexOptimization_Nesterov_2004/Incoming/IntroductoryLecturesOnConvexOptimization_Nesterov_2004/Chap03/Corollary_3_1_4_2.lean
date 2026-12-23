/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_1_4_2.lean
Corollary 3.1.4.2 identifies closed convex sets from agreement of their support functions on a
common finite-value domain. The common domain also determines whether the sets are empty. -/
#check (@_root_.SupportFunction.eq_of_support_function_eq_on_finite_domain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (Q₁ Q₂ : Set E), IsClosed Q₁ → IsClosed Q₂ → Convex ℝ Q₁ → Convex ℝ Q₂ →
      finite_domain (SupportFunction.support_function_primal Q₁) =
        finite_domain (SupportFunction.support_function_primal Q₂) →
      Set.EqOn (SupportFunction.support_function_primal Q₁)
        (SupportFunction.support_function_primal Q₂)
        (finite_domain (SupportFunction.support_function_primal Q₁)) →
      Q₁ = Q₂)
