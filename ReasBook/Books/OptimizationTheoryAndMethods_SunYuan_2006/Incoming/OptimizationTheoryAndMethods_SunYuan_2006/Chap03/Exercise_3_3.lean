/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.QuarticBenchmark
import SunYuanOptimizationTheoryMethods.Chapter03.Exercise_3_3

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Exercise_3_3.lean
The quartic Newton benchmark objective uses the fixed symmetric matrix and its
quadratic form on ℝ⁴ for every real weight σ.
-/
#check (_root_.QuarticBenchmark.objective_apply :
  ∀ (σ : ℝ) (x : EuclideanSpace ℝ (Fin 4)),
    QuarticBenchmark.objective σ x =
      (1 / 2 : ℝ) * ‖x‖ ^ (2 : ℕ) +
        (σ / 4) * (QuarticBenchmark.quadraticForm x) ^ (2 : ℕ))

#check (_root_.QuarticBenchmark.matrix : Matrix (Fin 4) (Fin 4) ℝ)
#check (_root_.QuarticBenchmark.quadraticForm : EuclideanSpace ℝ (Fin 4) → ℝ)
#check (_root_.QuarticBenchmark.objective : ℝ → EuclideanSpace ℝ (Fin 4) → ℝ)
#check (_root_.QuarticBenchmark.sigmaOne : ℝ)
#check (_root_.QuarticBenchmark.sigmaTenThousand : ℝ)
#check (_root_.QuarticBenchmark.initialPoint70 : EuclideanSpace ℝ (Fin 4))
#check (_root_.QuarticBenchmark.initialPoint50 : EuclideanSpace ℝ (Fin 4))
#check SunYuan.TestFunctions.Runs.exercise_3_3_endpoints
#check SunYuan.QuarticRuns.convergence
#check SunYuan.QuarticRuns.pure_order
