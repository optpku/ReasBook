/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_5
import ReasLib.Analysis.Seminorm.DualNorm
import ReasLib.Analysis.InnerProductSpace.ClosedBall

universe u

/- The supremum of a real continuous linear functional on the closed unit ball is its
operator norm. The ball is symmetric, so every absolute evaluation is also a signed evaluation
at some point of the ball. The signed formula is `ContinuousLinearMap.norm_eq_sSup_eval_closedUnitBall`
with the equality reversed. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_3.lean
The support function of the Euclidean closed unit ball in `ℝ^n` at `s` equals the Euclidean
norm of `s`, i.e. `√(∑ i, (s i)^2)`. -/
#check (_root_.sSup_real_inner_closedUnitBall_eq_norm :
  ∀ {n : ℕ} (s : EuclideanSpace ℝ (Fin n)),
    sSup ((fun x : EuclideanSpace ℝ (Fin n) ↦ inner ℝ s x) ''
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1) = ‖s‖)

#check (_root_.Seminorm.dualNorm_normSeminorm_eq_norm :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (s : E),
    (normSeminorm ℝ E).dualNorm s = ‖s‖)
