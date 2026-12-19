/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.StaticProduction
import ReasLib.Optimization.DynamicProduction
import ReasLib.Optimization.Algorithms.Subgradient.BarrierRate

open scoped BigOperators

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_17.lean
Theorem 7.17 compares finite-horizon dynamic geometric-mean growth with the optimal static
geometric-mean efficiency of Definition 7.73. Its final conclusion is that the explicit
barrier subgradient rate tends to zero. -/
#check (_root_.DynamicProduction.averageGrowthRate_ge_optimalStatic :
  ∀ {X : Type u}
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P)
    (xStatic : P)
    (_ : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic)
    {ν : ℝ}
    (_ :
      Real.log (staticProductionAverageEfficiency ψ xStatic) -
          (∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ)) / ((N : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν N),
    DynamicProduction.averageGrowthRate ψ x ≥
      sSup (Set.range (staticProductionAverageEfficiency ψ)) *
        Real.exp (-barrierSubgradientRelativeAccuracyDelta ν N))

#check (_root_.DynamicProduction.averageGrowthRate_ge_static_of_log_gap :
  ∀ {X : Type u}
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (x : Fin (N + 1) → P)
    (xStatic : P)
    {ν : ℝ}
    (_ :
      Real.log (staticProductionAverageEfficiency ψ xStatic) -
          (∑ k : Fin (N + 1), Real.log (ψ k (x k) : ℝ)) / ((N : ℝ) + 1) ≤
        barrierSubgradientRelativeAccuracyDelta ν N),
    DynamicProduction.averageGrowthRate ψ x ≥
      staticProductionAverageEfficiency ψ xStatic *
        Real.exp (-barrierSubgradientRelativeAccuracyDelta ν N))

#check (_root_.staticEfficiency_isMaxOn_of_totalOutput :
  ∀ {X : Type u}
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (xStatic : P)
    (_ : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic),
    IsMaxOn (staticProductionAverageEfficiency ψ) Set.univ xStatic)

#check (_root_.staticProductionAverageEfficiency_eq_sSup_of_optimalStaticStrategy :
  ∀ {X : Type u}
    {P : Set X} {N : ℕ}
    (ψ : Fin (N + 1) → P → {r : ℝ // 0 < r})
    (xStatic : P)
    (_ : IsMaxOn (staticProductionTotalOutput ψ) Set.univ xStatic),
    sSup (Set.range (staticProductionAverageEfficiency ψ)) =
      staticProductionAverageEfficiency ψ xStatic)

#check (_root_.barrierSubgradientRelativeAccuracyDelta_tendsto_zero :
  ∀ (ν : NNReal),
    Filter.Tendsto
      (fun N : ℕ ↦ barrierSubgradientRelativeAccuracyDelta (ν : ℝ) N)
      Filter.atTop (nhds 0))
