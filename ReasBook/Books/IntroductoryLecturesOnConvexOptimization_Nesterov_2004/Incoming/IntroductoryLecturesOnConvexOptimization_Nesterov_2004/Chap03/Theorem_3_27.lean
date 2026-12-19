/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.Intersection
import ReasLib.Analysis.Convex.SupportFunction.FiniteDomain

universe u

open scoped SupportFunction

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_27.lean
Theorem 3.27 [Chapter3_2.json:22]. For bounded convex sets `Q₁` and `Q₂` with nonempty
interior intersection in a finite-dimensional real inner-product space, the support value of
`Q₁ ∩ Q₂` at `x` is the attained minimum over `y` of `ξ[Q₁] (x + y) + ξ[Q₂] (-y)`.

Support functions are closure-invariant, so the proof uses the compact convex closures.
Testing the translated sum against any common point gives the lower bound. A ball in the
common interior gives coercivity and hence attainment. At a minimizer the two active
support faces intersect, giving the reverse inequality.
-/
#check (@_root_.SupportFunction.support_function_primal_inter_isLeast_add :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Q₁ Q₂ : Set E},
    Bornology.IsBounded Q₁ → Convex ℝ Q₁ →
    Bornology.IsBounded Q₂ → Convex ℝ Q₂ →
    (interior (Q₁ ∩ Q₂)).Nonempty → ∀ x : E,
    IsLeast
      (Set.range fun y : E ↦ ξ[Q₁] (x + y) + ξ[Q₂] (-y))
      (ξ[Q₁ ∩ Q₂] x))

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a nonempty compact set is finite in every direction. -/
lemma supportFunction_ne_top_ne_bot_of_isCompact
    {Q : Set E} (hQ_compact : IsCompact Q) (hQ_nonempty : Q.Nonempty) (x : E) :
    ξ[Q] x ≠ ⊤ ∧ ξ[Q] x ≠ ⊥ := by
  exact mem_finite_domain_iff.mp
    (SupportFunction.mem_finite_domain_support_function_primal Q hQ_nonempty hQ_compact.isBounded x)
