/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Portfolio

open scoped BigOperators
open Matrix

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_77.lean
Definition 7.77 takes the geometric mean of the period returns over `0, ..., N`.
Each period return is the dot product of the price relatives `c k` with the
feasible simplex weights `x k`. The cumulative return is their product, and
the average growth rate is its `1 / (N + 1)` real power. Returns in `NNReal`
may be zero. A constant trace recovers the fixed-weight product of
`constantShareObjective` in Definition 7.75. Definition 7.74 and Theorem 7.16
treat geometric means of strictly positive real outputs.
-/
#check (_root_.Portfolio.averageGrowthRate :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))},
    (Fin (N + 1) → Fin n → NNReal) → (Fin (N + 1) → P) → NNReal)

#check (_root_.Portfolio.cumulativeReturn :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))},
    (Fin (N + 1) → Fin n → NNReal) → (Fin (N + 1) → P) → NNReal)

#check (_root_.Portfolio.cumulativeReturn_eq_prod :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal) (x : Fin (N + 1) → P),
    _root_.Portfolio.cumulativeReturn c x =
      ∏ k : Fin (N + 1), c k ⬝ᵥ (x k).val.val)

#check (_root_.Portfolio.averageGrowthRate_eq_rpow :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal) (x : Fin (N + 1) → P),
    _root_.Portfolio.averageGrowthRate c x =
      _root_.Portfolio.cumulativeReturn c x ^ ((1 : ℝ) / (N + 1)))

#check (_root_.Portfolio.averageGrowthRate_eq_prod_rpow :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    (c : Fin (N + 1) → Fin n → NNReal) (x : Fin (N + 1) → P),
    _root_.Portfolio.averageGrowthRate c x =
      (∏ k : Fin (N + 1), c k ⬝ᵥ (x k).val.val) ^ ((1 : ℝ) / (N + 1)))
