/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_11.lean
Definition 5.0.11 gives the primal Hessian local norm `‖v‖[f; x]` of a direction `v`
at a base point `x` for a real-valued function `f`. -/
#check (@ConvexAnalysis.hessianLocalNorm :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
    (E → ℝ) → E → E → ℝ)

/- The source-facing square-root formula is the owner expansion theorem. -/
#check (@ConvexAnalysis.hessianLocalNorm_def :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    (f : E → ℝ) (x v : E),
    ConvexAnalysis.hessianLocalNorm f x v = Real.sqrt (inner ℝ v (hessian f x v)))
