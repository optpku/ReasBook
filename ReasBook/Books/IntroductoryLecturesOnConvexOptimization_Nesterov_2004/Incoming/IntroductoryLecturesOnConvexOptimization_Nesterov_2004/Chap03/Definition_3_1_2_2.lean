/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_9
import ReasLib.Analysis.Convex.SupportFunction.ExtendedReal

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_2_2.lean
The support function of a set `Q` in a real inner-product space sends each direction `x`
to the supremum in `EReal` of the inner products `inner ℝ g x` for `g ∈ Q`, coerced
before taking the supremum. The textbook `ℝⁿ` statement is the specialization
`E = EuclideanSpace ℝ (Fin n)`.
-/
#check (@_root_.SupportFunction.support_function_primal :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E], Set E → E → EReal)

/- The canonical companion theorem gives the defining evaluation formula. -/
#check (@_root_.SupportFunction.support_function_primal_apply_eq_sSup :
  ∀ {E : Type u} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E] (Q : Set E) (x : E),
    SupportFunction.support_function_primal Q x = sSup ((fun g ↦ (inner ℝ g x : EReal)) '' Q))
