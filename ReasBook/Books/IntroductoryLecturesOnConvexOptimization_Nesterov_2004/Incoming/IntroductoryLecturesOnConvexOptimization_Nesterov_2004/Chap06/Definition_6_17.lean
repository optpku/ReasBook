/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.VariationalInequality

noncomputable section

open Module

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Definition_6_17.lean
Definition 6.17 treats the finite-dimensional real normed-space specialization of an
affine variational inequality problem. Its feasible set is bounded, closed and convex,
and the linear part of its affine operator into the algebraic dual is nonnegative on the diagonal.
-/
#check (@_root_.AffineVariationalInequalityProblem.{u} :
  (E : Type u) → [NormedAddCommGroup E] → [NormedSpace ℝ E] → Type u)

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

namespace AffineVariationalInequalityProblem

/-- An affine variational inequality problem can be evaluated as its canonical affine operator
`B : E → E*`. -/
instance instCoeFun : CoeFun (AffineVariationalInequalityProblem E) (fun _ ↦ E → Dual ℝ E) where
  coe := fun problem => problem.operator

/-- Evaluating an affine variational inequality problem returns its affine operator value. -/
@[simp] theorem coe_apply
    (problem : AffineVariationalInequalityProblem E) (w : E) :
    problem w = problem.operator w :=
  rfl

end AffineVariationalInequalityProblem

end
