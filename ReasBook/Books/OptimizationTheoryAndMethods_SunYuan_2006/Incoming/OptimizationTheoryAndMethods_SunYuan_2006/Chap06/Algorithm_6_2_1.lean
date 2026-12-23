/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib
import ReasLib.Optimization.LineSearch.ConicModel

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap06/Algorithm_6_2_1.lean
Algorithm 6.2.1 describes one-dimensional smooth optimization with a conic model.
The book's indices `k = 1, 2, ...` are represented literally, and the objective and
derivative samples are derived from `f` and `deriv f` at the iterates. The trajectory
requires `HasDerivAt` at each `x k` for `k ≥ 1`. Step `0` gives `x 1 = x1` and
`s 1 = s1`; Step `k.1` gives `x (k + 1) = x k + s k`; Step `k.3` gives the
formulas for `rho k` and `gamma k`; and Step `k.4` gives the formula for
`s (k + 1)`. The square root and divisions have explicit validity conditions for
`k ≥ 1`.
-/
#check (_root_.LineSearch.ConicModel.Trajectory : (ℝ → ℝ) → Type)

#check (_root_.LineSearch.ConicModel.rhoRadicand : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
#check (_root_.LineSearch.ConicModel.rho : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
#check (_root_.LineSearch.ConicModel.gammaDenominator : ℝ → ℝ → ℝ → ℝ)
#check (_root_.LineSearch.ConicModel.gamma : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ)
#check (_root_.LineSearch.ConicModel.stepDenominator : ℝ → ℝ → ℝ → ℝ)
#check (_root_.LineSearch.ConicModel.nextStep : ℝ → ℝ → ℝ → ℝ → ℝ)
#check (@_root_.LineSearch.ConicModel.Trajectory.iterates :
  {f : ℝ → ℝ} → _root_.LineSearch.ConicModel.Trajectory f → ℕ → ℝ)
