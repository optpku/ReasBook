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

#check (@_root_.SupportFunction.mem_finite_domain_support_function_primal :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (_ : Q.Nonempty) (_ : Bornology.IsBounded Q) (x : E),
    x ∈ finite_domain (SupportFunction.support_function_primal Q))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_11.lean
Proposition 3.11. If `Q` is nonempty and bounded, the domain `dom ξ[Q]` is the whole space.
The chapter notation `ξ[Q]` denotes the primal support function, and `dom` agrees with
`finite_domain` by extensionality: both membership tests exclude `⊤` and `⊥`.
The textbook `ℝⁿ` statement is the specialization `E = EuclideanSpace ℝ (Fin n)`. -/
#check (@_root_.SupportFunction.finite_domain_support_function_primal_eq_univ :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]
    (Q : Set E) (_ : Q.Nonempty) (_ : Bornology.IsBounded Q),
    finite_domain (SupportFunction.support_function_primal Q) = Set.univ)
