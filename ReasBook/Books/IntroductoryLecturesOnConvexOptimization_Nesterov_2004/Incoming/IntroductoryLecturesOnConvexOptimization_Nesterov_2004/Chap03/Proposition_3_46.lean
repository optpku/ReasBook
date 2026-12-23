/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.CuttingPlane.BestValue

universe v

open MeasureTheory

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_46.lean:
Proposition 3.46: let `X = feasibleSubsequence Q querySeq` be the canonical selected feasible
subsequence of a raw query sequence `querySeq`, and let
`i(k) = Nat.count (fun j ↦ querySeq j ∈ Q) k` be the corresponding selected-feasible prefix count.
If `querySeq k` is feasible, if `f` is `M`-Lipschitz on `B₂(xStar, R)`, if `xStar` realizes the
infimum of `f` on that ball, and if the raw feasible query `querySeq k` satisfies the standard
distance estimate to `xStar`, then the best sampled objective value among the first `i(k) + 1`
selected feasible points satisfies the same decay estimate relative to
`sInf (f '' Metric.closedBall xStar R)`.
The count of feasible indices strictly before `k` identifies the raw feasible query `querySeq k`
in the feasible subsequence, so its distance estimate applies at the last index of the prefix.
-/
#check (_root_.CuttingPlane.bestValue_gap_le_of_feasible :
  ∀ {E : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]
    (μ : Measure E)
    {f : E → ℝ} {Q : Set E} {querySeq : ℕ → E} {xStar x0 : E} {R : ℝ} {M : NNReal}
    (k : ℕ)
    (_ : LipschitzOnWith M f (Metric.closedBall xStar R))
    (_ : IsMinOn f (Metric.closedBall xStar R) xStar)
    (_ : querySeq k ∈ Q)
    (_ : querySeq k ∈ Metric.closedBall xStar R)
    (_ :
      ‖querySeq k - xStar‖ ≤
        R *
          Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
            Real.rpow
              (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
              (1 / (Module.finrank ℝ E : ℝ))),
    (⨅ j : Fin (@Nat.count (fun j ↦ querySeq j ∈ Q) (Classical.decPred _) k + 1),
      f (feasibleSubsequence Q querySeq j)) -
        sInf (f '' Metric.closedBall xStar R) ≤
      (M : ℝ) * R *
        Real.rpow (1 - 1 / (((Module.finrank ℝ E : ℝ) + 1) ^ (2 : ℕ))) ((k : ℝ) / 2) *
          Real.rpow
            (Measure.real μ (Metric.closedBall x0 R) / Measure.real μ Q)
            (1 / (Module.finrank ℝ E : ℝ)))
