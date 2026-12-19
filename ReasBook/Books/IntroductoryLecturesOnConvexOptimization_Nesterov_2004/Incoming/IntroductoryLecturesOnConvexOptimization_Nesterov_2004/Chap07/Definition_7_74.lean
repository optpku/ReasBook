/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_16
import ReasLib.Optimization.DynamicProduction

open scoped BigOperators

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_74.lean
Definition 7.74. The average rate of growth over periods 0 through N is the geometric mean
of the strictly positive stage outputs ψₖ(xₖ) along the realized adaptive strategy trace x.
The feasible points belong to P, and the stagewise outputs may vary with the period.
The sequence-level geometric mean evaluates the realized outputs at horizon N using the
neutral value 1 beyond the horizon. Static production efficiency is the comparison
quantity in Theorem 7.17.
-/
#check (_root_.DynamicProduction.averageGrowthRate :
  ∀ {X : Type u} {P : Set X} {N : ℕ},
    (Fin (N + 1) → P → {r : ℝ // 0 < r}) → (Fin (N + 1) → P) → ℝ)

/- The geometric mean is the product of the realized outputs with exponent 1/(N+1). -/
#check (_root_.DynamicProduction.averageGrowthRate_eq_prod_rpow :
  ∀ {X : Type u} {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r}) (x : Fin (N + 1) → P),
    DynamicProduction.averageGrowthRate ψ x =
      Real.rpow (∏ k : Fin (N + 1), (ψ k (x k) : ℝ)) ((1 : ℝ) / (N + 1 : ℝ)))
