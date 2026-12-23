/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.Subgradient.BarrierRate

universe u

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_16.lean
Theorem 7.16. An upper bound by the explicit barrier subgradient rate on the averaged
logarithmic loss relative to the positive reference value yields exponential and linearized
lower bounds on the geometric mean of the first k + 1 positive iterate values.
-/
#check (_root_.positiveIterateGeometricMean_relative_accuracy_of_log_rate :
  ∀ {X : Type u} (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X)
    (ψStar : {r : ℝ // 0 < r}) {ν : ℝ} (k : ℕ),
    Real.log (ψStar : ℝ) -
        (Finset.sum (Finset.range (k + 1)) fun i ↦ Real.log (ψ (x i) : ℝ)) /
          ((k : ℝ) + 1) ≤ barrierSubgradientRelativeAccuracyDelta ν k →
      positiveIterateGeometricMean ψ x k ≥
          (ψStar : ℝ) * Real.exp (-barrierSubgradientRelativeAccuracyDelta ν k) ∧
        positiveIterateGeometricMean ψ x k ≥
          (ψStar : ℝ) * (1 - barrierSubgradientRelativeAccuracyDelta ν k))

section

variable {X : Type u} (ψ : X → {r : ℝ // 0 < r}) (x : ℕ → X) (k : ℕ)

/- The product of the first k + 1 iterate values is strictly positive because each factor is. -/
#check (_root_.Finset.prod_pos (fun i _ ↦ (ψ (x i)).property) :
  0 < Finset.prod (Finset.range (k + 1)) (fun i ↦ (ψ (x i) : ℝ)))

end
