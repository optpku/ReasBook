/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_17.lean
Theorem 3.17 (1): if `Q₂` is a nonempty closed convex subset of a real Hilbert space and
the support function of `Q₁` is bounded above by that of `Q₂` at every vector in `dom ξ[Q₂]`,
then `Q₁ ⊆ Q₂`. The textbook considers the specialization to `ℝⁿ`. -/
#check (@_root_.SupportFunction.subset_of_support_function_le_on_finite_domain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (Q₁ Q₂ : Set E), Q₂.Nonempty → IsClosed Q₂ → Convex ℝ Q₂ →
      (∀ g ∈ finite_domain (SupportFunction.support_function_primal Q₂),
        SupportFunction.support_function_primal Q₁ g ≤
          SupportFunction.support_function_primal Q₂ g) →
      Q₁ ⊆ Q₂)

/- Theorem 3.17 (2): if two closed convex sets in a real Hilbert space have the same
effective domain for their support functions and those support functions agree on that common
domain, then the sets are equal. -/
#check (@_root_.SupportFunction.eq_of_support_function_eq_on_finite_domain :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    ∀ (Q₁ Q₂ : Set E), IsClosed Q₁ → IsClosed Q₂ → Convex ℝ Q₁ → Convex ℝ Q₂ →
      finite_domain (SupportFunction.support_function_primal Q₁) =
        finite_domain (SupportFunction.support_function_primal Q₂) →
      Set.EqOn (SupportFunction.support_function_primal Q₁)
        (SupportFunction.support_function_primal Q₂)
        (finite_domain (SupportFunction.support_function_primal Q₁)) →
      Q₁ = Q₂)

open scoped ConvexAnalysis SupportFunction

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Comparison on the chapter effective domain of the support function of a nonempty
closed convex set `Q₂` implies inclusion in `Q₂`. -/
theorem subset_of_supportFunction_le_on_domain
    (Q₁ Q₂ : Set E) (hQ₂_nonempty : Q₂.Nonempty)
    (hQ₂_closed : IsClosed Q₂) (hQ₂_convex : Convex ℝ Q₂)
    (hξ : ∀ g ∈ dom ξ[Q₂], ξ[Q₁] g ≤ ξ[Q₂] g) :
    Q₁ ⊆ Q₂ := by
  apply SupportFunction.subset_of_support_function_le_on_finite_domain
    Q₁ Q₂ hQ₂_nonempty hQ₂_closed hQ₂_convex
  intro g hg
  exact hξ g (mem_extendedRealEffectiveDomain_iff.mpr (mem_finite_domain_iff.mp hg))
