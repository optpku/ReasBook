/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.DistancePenalty

universe u

-- `Metric.infDist` is the canonical distance-to-set API, with lower-bound
-- characterization `Metric.isGLB_infDist`, and local Chapter 10 precedent records penalty
-- objectives as explicit definitions with companion `_apply` theorems.

/-
OptimizationTheoryAndMethods_SunYuan_2006:Chap14/Definition_14_2_extra_2.lean
Chapter14 Definition 14.2-extra-2: for an objective `f`, feasible region `Y`, and penalty
parameter `σ`, the associated nonsmooth unconstrained penalty objective is
`x ↦ f x + σ * Metric.infDist x Y`, where `Metric.infDist x Y` is the canonical distance
from `x` to `Y`.
-/
#check (@_root_.distancePenaltyObjective :
  ∀ {X : Type u} [NormedAddCommGroup X], (X → ℝ) → Set X → ℝ → X → ℝ)

#check (@_root_.distancePenaltyObjective_apply :
  ∀ {X : Type u} [NormedAddCommGroup X] (f : X → ℝ) (Y : Set X) (σ : ℝ) (x : X),
    distancePenaltyObjective f Y σ x = f x + σ * Metric.infDist x Y)

#check (@_root_.distancePenaltyObjective_eq_of_mem :
  ∀ {X : Type u} [NormedAddCommGroup X] (f : X → ℝ) (Y : Set X) (σ : ℝ) {x : X},
    x ∈ Y → distancePenaltyObjective f Y σ x = f x)
