/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_55
import ReasLib.Optimization.Algorithms.Ellipsoid.BestValue

open MeasureTheory

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_2_11.lean
Theorem 3.2.11 gives the best feasible objective value estimate for the cutting-plane
method. The selected sample `xSeq (i k)` lies in the closed ball of radius `R` about
the minimizer `xStar` and satisfies the geometric distance bound involving the volume
ratio of the closed ball about `x0` to `Q`. The minimum objective over the first
`i k + 1` samples is at most the value at that sample. Lipschitz continuity on the
ball then bounds the gap to `f xStar` by `M` times the assumed distance bound.
-/
#check (_root_.EllipsoidMethod.best_value_gap_le_of_volume_ratio_decay :
    ∀ {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {xStar x0 : EuclideanSpace ℝ (Fin n)} {R : ℝ} {M : NNReal} {Q : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} {i : ℕ → ℕ} (k : ℕ)
    (hxStar_opt : IsMinOn f (Metric.closedBall xStar R) xStar)
    (hf_lipschitz : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hselected_mem : xSeq (i k) ∈ Metric.closedBall xStar R)
    (hselected_dist :
      ‖xSeq (i k) - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              ((volume (Metric.closedBall x0 R)).toReal / (volume Q).toReal)
              (1 / (n : ℝ))),
    bestFunctionValueUpTo (fun j ↦ f (xSeq j)) (i k) - f xStar ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((n : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            ((volume (Metric.closedBall x0 R)).toReal / (volume Q).toReal)
            (1 / (n : ℝ)))
