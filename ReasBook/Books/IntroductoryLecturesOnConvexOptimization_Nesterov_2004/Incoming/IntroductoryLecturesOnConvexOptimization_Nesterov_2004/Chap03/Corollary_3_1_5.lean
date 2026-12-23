/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Theorem_3_17
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Corollary_3_1_5.lean
Corollary 3.1.5 (1) gives inclusion in a nonempty closed convex set by comparison of support
functions on the finite domain of the containing set's support function. -/
#check (@_root_.SupportFunction.subset_of_support_function_le_on_finite_domain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (Q₁ Q₂ : Set E), Q₂.Nonempty → IsClosed Q₂ → Convex ℝ Q₂ →
      (∀ g ∈ finite_domain (SupportFunction.support_function_primal Q₂),
        SupportFunction.support_function_primal Q₁ g ≤
          SupportFunction.support_function_primal Q₂ g) →
      Q₁ ⊆ Q₂)

/- Corollary 3.1.5 (2) gives equality of closed convex sets by comparing support functions
on their common finite-value domain. Equality of the domains also determines whether both
sets are empty. -/
#check (@_root_.SupportFunction.eq_of_support_function_eq_on_finite_domain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (Q₁ Q₂ : Set E), IsClosed Q₁ → IsClosed Q₂ → Convex ℝ Q₁ → Convex ℝ Q₂ →
      finite_domain (SupportFunction.support_function_primal Q₁) =
        finite_domain (SupportFunction.support_function_primal Q₂) →
      Set.EqOn (SupportFunction.support_function_primal Q₁)
        (SupportFunction.support_function_primal Q₂)
        (finite_domain (SupportFunction.support_function_primal Q₁)) →
      Q₁ = Q₂)
