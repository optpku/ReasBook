/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.OneSidedRounding.Bounds
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_27

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_7.lean
Theorem 7.7 bounds the number of updates of Algorithm 7.7 from an initial translated
`R`-rounding `W[1](v₀, G₀) ⊆ C ⊆ W[R](v₀, G₀)`. The stopping test uses the
maximal dual distance `rₖ` from `vₖ` over `C`, and the step excess is
`σₖ = (rₖ - n) / (n + 1)`. The proof propagates unit ellipsoid containment and
compares the sum of the log determinant increments with the geometric upper
bound `2 n log R`. In dimension one the increment is exactly `2 log (1 + σₖ)`.
-/
#check (@_root_.OneSidedRounding.Run.iterations_le :
  ∀ {n : ℕ} {C : Set (EuclideanSpace ℝ (Fin n))} {gamma R : ℝ}
    {v0 : EuclideanSpace ℝ (Fin n)} {G0 : Matrix (Fin n) (Fin n) ℝ}
    (algorithm : OneSidedRounding.Run C gamma v0 G0),
    1 ≤ n → ∀ {T : ℕ}, IsBetaRounding C R G0 v0 →
    (∀ k : ℕ, k < T → ¬ algorithm.stoppingCriterion k) →
    (∀ k : ℕ, k < T →
      ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) ≤ algorithm.oneSidedRoundingSigma k) →
    algorithm.oneSidedRoundingSigma T <
      ((n : ℝ) / (n + 1 : ℝ)) * (gamma - 1) →
    (T : ℝ) ≤ ((1 + 2 * gamma) * (2 + gamma)) / (2 * (gamma - 1) ^ (2 : ℕ)) *
      (n : ℝ) * Real.log R)
