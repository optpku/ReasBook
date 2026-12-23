/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.LevelMethod.DiameterBound

universe u

open scoped LevelMethodNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_57.lean
The boundedness assumption ensures that `D = Metric.diam Q` represents a finite extended
diameter. The real diameter is `ENNReal.toReal (Metric.ediam Q)`, which gives zero on unbounded
sets. The Euclidean feasible set `Q ⊆ ℝⁿ` is a specialization of this pseudometric formulation.
The explicit block estimate supplies the input that convexity and Lipschitz hypotheses would
otherwise help establish.

For the stopping bound, suppose `δ_k > ε` up to the cap. Working backwards, partition the
indices into maximal consecutive blocks on which the terminal gap is at least `(1 - α)` times
the initial gap. The interval estimate bounds each block by
`M_f^2 D^2 / ((1 - α)^2 δ_p^2)` using its terminal gap `δ_p`. The gap thresholds increase
geometrically towards earlier blocks by the factor `(1 - α)⁻¹`, and the geometric series bounds
the total number of iterations.
-/
#check (_root_.LevelMethodHistory.exists_stop_le_iterationCap_and_sub_optimum_le_of_diam :
    ∀ {X : Type u} [PseudoMetricSpace X]
    {Q : Set X} (_ : Bornology.IsBounded Q)
    {history : LevelMethodHistory} {fStar : ℝ}
    {M_f : NNReal} {ε : Set.Ioi (0 : ℝ)} {α : Set.Ioo (0 : ℝ) 1}
    (_ : ∀ k : ℕ, history.approximateOptimalValue k ≤ fStar)
    (_ :
      ∀ {k p : ℕ}, k ≤ p →
        δ[history](p) ≥ (1 - α) * δ[history](k) →
        0 < δ[history](p) →
        ((p + 1 - k : ℕ) : ℝ) ≤
          (M_f ^ (2 : ℕ) * (Metric.diam Q) ^ (2 : ℕ)) /
            ((1 - α) ^ (2 : ℕ) * δ[history](p) ^ (2 : ℕ))),
    (∃ k ≤ levelMethodIterationCap M_f (Metric.diam Q) ε α,
      history.shouldStop ε k) ∧
      ∀ k : ℕ,
        history.shouldStop ε k →
          history.optimalValue k - fStar ≤ ε)
