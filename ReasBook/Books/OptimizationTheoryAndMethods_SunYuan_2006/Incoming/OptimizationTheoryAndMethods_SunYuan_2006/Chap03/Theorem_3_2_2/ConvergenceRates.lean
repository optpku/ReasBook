/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.Convergence.QRate

open Filter
open scoped Topology

universe u

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap03/Theorem_3_2_2/ConvergenceRates.lean -/
#check (_root_.hasLinearConvergenceTo_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    HasLinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) 1, ∀ k : ℕ, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖))

#check (_root_.hasEventuallyLinearConvergenceTo_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    HasEventuallyLinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      (∃ c ∈ Set.Ioo (0 : ℝ) 1,
        ∀ᶠ k in atTop, ‖x (k + 1) - xStar‖ ≤ c * ‖x k - xStar‖))

#check (_root_.hasSuperlinearConvergenceTo_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    HasSuperlinearConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ((fun k ↦ ‖x (k + 1) - xStar‖) =o[atTop] fun k ↦ ‖x k - xStar‖))

#check (_root_.hasQuadraticConvergenceTo_iff :
  ∀ {E : Type u} [NormedAddCommGroup E] (x : ℕ → E) (xStar : E),
    HasQuadraticConvergenceTo x xStar ↔ Tendsto x atTop (𝓝 xStar) ∧
      ((fun k ↦ ‖x (k + 1) - xStar‖) =O[atTop] fun k ↦ ‖x k - xStar‖ ^ (2 : ℕ)))
