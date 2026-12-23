/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Normed.Lp.NormalizedRows

open scoped BigOperators

universe u v

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_22.lean
Proposition 6.22: for the row map with coordinates `x ↦ a_j(x)`, the supremum of
`∑ⱼ u_j a_j(x)` over the ambient closed unit ball of `E` and the weighted closed unit ball
of `weightedRowEuclideanSeminorm a` in `EuclideanSpace ℝ ι` is bounded above by
`(∑ⱼ ‖a_j‖)^(1/2)`.
-/
#check (_root_.ContinuousLinearMap.weightedRowPairing_sSup_le_sqrt_sum_rowNorms :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {ι : Type v} [Fintype ι]
    (a : ι → StrongDual ℝ E),
    sSup ((fun xu : E × EuclideanSpace ℝ ι ↦ ∑ j : ι, xu.2 j * a j xu.1) ''
      Set.prod {x : E | ‖x‖ ≤ 1}
        {u : EuclideanSpace ℝ ι | ContinuousLinearMap.weightedRowEuclideanSeminorm a u ≤ 1}) ≤
      Real.sqrt (∑ j : ι, ‖a j‖))
