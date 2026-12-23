/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.Subdifferential


universe u

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

open scoped SupportFunction

/- The support function `ξ[Q]` takes a pointwise supremum in `EReal`. Its positive homogeneity
is expressed by multiplication in `EReal`, with both a bundled nonnegative scalar and a real
scalar with an explicit nonnegativity hypothesis.

For the zero scalar the inner-product image of the nonempty set is the singleton `{0}`.
For a positive scalar, the supremum commutes with multiplication by that scalar. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_10.lean
Proposition 3.10. The support function of a nonempty set in a real inner-product space is
positively homogeneous for every bundled nonnegative scalar. The textbook `ℝⁿ`
statement is the specialization `E = EuclideanSpace ℝ (Fin n)`. -/
#check (_root_.SupportFunction.support_function_primal_nnreal_smul :
  ∀ (Q : Set E) (hQ : Q.Nonempty) (x : E) (τ : NNReal),
    ξ[Q] (τ • x) = (τ : EReal) * ξ[Q] x)

/- The real-scalar form follows by bundling the nonnegative scalar. -/
#check (_root_.SupportFunction.support_function_primal_nonneg_smul :
  ∀ (Q : Set E) (hQ : Q.Nonempty) (x : E) (τ : ℝ) (hτ : 0 ≤ τ),
    ξ[Q] (τ • x) = (τ : EReal) * ξ[Q] x)
