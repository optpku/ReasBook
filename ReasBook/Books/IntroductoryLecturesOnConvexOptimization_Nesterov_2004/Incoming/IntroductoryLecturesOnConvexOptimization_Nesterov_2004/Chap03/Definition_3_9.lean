/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.PointwiseSupremumOn
import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

universe u

noncomputable section

variable {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_9.lean
The textbook support function `ξ_Q` on `ℝⁿ` is the specialization to
`E = EuclideanSpace ℝ (Fin n)`. Its defining pointwise supremum takes the inner
products with vectors of `Q`, coerced to `EReal` before taking the supremum.
-/
#check (@_root_.SupportFunction.support_function_primal :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → E → EReal)

#check (@_root_.SupportFunction.support_function_primal_apply_eq_sSup :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E) (x : E),
    SupportFunction.support_function_primal Q x = sSup ((fun g ↦ (inner ℝ g x : EReal)) '' Q))

#check (@_root_.SupportFunction.support_function_primal_convexHull_eq :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E),
    SupportFunction.support_function_primal (convexHull ℝ Q) =
      SupportFunction.support_function_primal Q)

/-- Definition 3.9: for a set `Q ⊆ ℝⁿ`, the support function of `Q` is the extended-real-valued
function sending `x` to the supremum of the inner products `⟪g, x⟫` over `g ∈ Q`. The textbook
`ℝⁿ` statement is the specialization `E = EuclideanSpace ℝ (Fin n)`. -/
def primalERealSupportFunction (Q : Set E) : E → EReal :=
  SupportFunction.support_function_primal Q

/- Source-facing Lean notation for the textbook support function `ξ_Q`. -/
namespace SupportFunction

scoped notation:max "ξ[" Q "]" => primalERealSupportFunction Q

end SupportFunction

open scoped SupportFunction

/-- The support function is given by the defining `EReal` supremum of the inner products with
vectors in `Q`. -/
@[simp] theorem primalERealSupportFunction_apply (Q : Set E) (x : E) :
    ξ[Q] x = sSup ((fun g ↦ ↑(inner ℝ g x)) '' Q) :=
  SupportFunction.support_function_primal_apply_eq_sSup Q x

/-- The support function is unchanged when `Q` is replaced by its convex hull. -/
theorem supportFunction_convexHull_eq (Q : Set E) :
    ξ[convexHull ℝ Q] = ξ[Q] :=
  SupportFunction.support_function_primal_convexHull_eq Q

end
