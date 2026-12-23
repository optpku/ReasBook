/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Portfolio

open scoped BigOperators
open Matrix

/- The price relatives `c` and fixed simplex weights `x` determine the cumulative return
`∏_{k=0}^N ⟪c_k, x⟫`. On a feasible set `P`, `isMaxOn_iff` expresses maximality
as pointwise comparison with each feasible portfolio. The optimal cumulative return is the
supremum of the objective image of `P`, and its `(N + 1)`-st root is the optimal average growth
rate. When a feasible maximizer exists, its cumulative return equals that supremum. -/

#check (_root_.Portfolio.constantShareReturn :
  ∀ {n N : ℕ}, (Fin (N + 1) → Fin n → NNReal) → stdSimplex NNReal (Fin n) → NNReal)

#check (_root_.Portfolio.constantShareReturn_eq_prod :
  ∀ {n N : ℕ} (c : Fin (N + 1) → Fin n → NNReal) (x : stdSimplex NNReal (Fin n)),
    Portfolio.constantShareReturn c x = ∏ k : Fin (N + 1), c k ⬝ᵥ x.1)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_75.lean
Definition 7.75. Any member of the argmax is an admissible choice of the textbook optimizer
`x_N^⋆`. The set records all feasible maximizers. -/
#check (_root_.Portfolio.constantShareArgmax :
  ∀ {n N : ℕ}, Set (stdSimplex NNReal (Fin n)) →
    (Fin (N + 1) → Fin n → NNReal) → Set (stdSimplex NNReal (Fin n)))

#check (_root_.Portfolio.mem_constantShareArgmax_iff :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal} {x : stdSimplex NNReal (Fin n)},
    x ∈ Portfolio.constantShareArgmax P c ↔
      x ∈ P ∧ IsMaxOn (Portfolio.constantShareReturn c) P x)

#check (_root_.Portfolio.optimalConstantShareReturn :
  ∀ {n N : ℕ}, Set (stdSimplex NNReal (Fin n)) → (Fin (N + 1) → Fin n → NNReal) → NNReal)

#check (_root_.Portfolio.optimalConstantShareReturn_eq_sSup :
  ∀ {n N : ℕ} (P : Set (stdSimplex NNReal (Fin n))) (c : Fin (N + 1) → Fin n → NNReal),
    Portfolio.optimalConstantShareReturn P c = sSup (Portfolio.constantShareReturn c '' P))

#check (_root_.Portfolio.optimalConstantShareReturn_eq_of_mem_argmax :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal} {xStar : stdSimplex NNReal (Fin n)},
    xStar ∈ Portfolio.constantShareArgmax P c →
      Portfolio.optimalConstantShareReturn P c = Portfolio.constantShareReturn c xStar)

#check (_root_.Portfolio.optimalConstantShareGrowthRate :
  ∀ {n N : ℕ}, Set (stdSimplex NNReal (Fin n)) → (Fin (N + 1) → Fin n → NNReal) → NNReal)

#check (_root_.Portfolio.optimalConstantShareGrowthRate_eq_rpow :
  ∀ {n N : ℕ} (P : Set (stdSimplex NNReal (Fin n))) (c : Fin (N + 1) → Fin n → NNReal),
    Portfolio.optimalConstantShareGrowthRate P c =
      Portfolio.optimalConstantShareReturn P c ^ ((1 : ℝ) / (N + 1 : ℝ)))

#check (_root_.Portfolio.optimalConstantShareGrowthRate_eq_of_mem_argmax :
  ∀ {n N : ℕ} {P : Set (stdSimplex NNReal (Fin n))}
    {c : Fin (N + 1) → Fin n → NNReal} {xStar : stdSimplex NNReal (Fin n)},
    xStar ∈ Portfolio.constantShareArgmax P c →
      Portfolio.optimalConstantShareGrowthRate P c =
        Portfolio.constantShareReturn c xStar ^ ((1 : ℝ) / (N + 1 : ℝ)))
