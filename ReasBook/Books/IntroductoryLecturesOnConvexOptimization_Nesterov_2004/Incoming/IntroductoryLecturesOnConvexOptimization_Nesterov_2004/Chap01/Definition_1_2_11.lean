/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Algorithm_1_2_10
import ReasLib.Optimization.Algorithms.OracleIteration

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_2_11.lean
For an information-set-based black-box iterative scheme, the analytical complexity is
the least number of oracle-call/update cycles needed to reach the chosen
`ε`-stopping criterion. It is the least element of the set of halting counts
and exists only if the scheme halts. -/
#check (_root_.GeneralIterativeScheme.IsAnalyticalComplexity :
  ∀ {Query : Type u} {Answer : Type v}, GeneralIterativeScheme Query Answer → ℕ → Prop)

#check (_root_.GeneralIterativeScheme.isAnalyticalComplexity_iff :
  ∀ {Query : Type u} {Answer : Type v} {scheme : GeneralIterativeScheme Query Answer} {N : ℕ},
    scheme.IsAnalyticalComplexity N ↔ scheme.HaltsAt N ∧ ∀ m < N, ¬ scheme.HaltsAt m)
