/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

module

public import ReasLib.Analysis.Convex.Continuous

open scoped WithTopConvexAnalysis

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_2_2.lean
A univariate closed convex `WithTop ℝ`-valued function has a real-valued representative
that is continuous relative to its entire effective domain.
-/
#check (_root_.ClosedConvexFunction.continuousOn_withTopRealPart :
  ∀ {f : ℝ → WithTop ℝ}, ClosedConvexFunction f → ContinuousOn (withTopRealPart f) (dom f))
