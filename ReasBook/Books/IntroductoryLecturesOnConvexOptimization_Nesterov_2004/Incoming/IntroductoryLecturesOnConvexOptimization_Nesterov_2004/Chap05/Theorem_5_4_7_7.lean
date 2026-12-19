/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_10_18
import ReasLib.Analysis.Convex.LiftedLogSumExp

universe v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Theorem_5_4_7_7.lean
Restricting the finite-family logarithmic barrier to the normalization hyperplane gives a barrier
on the closed lifted log-sum-exp region, with closure and interior taken in that hyperplane. -/
#check (_root_.LiftedLogSumExp.isBarrierFunctionOn :
  ∀ {ι : Type v} [Fintype ι],
    IsBarrierFunctionOn (closure (LiftedLogSumExp.relativeDomain (ι := ι)))
      (LiftedLogSumExp.relativeBarrierMap (ι := ι)))
