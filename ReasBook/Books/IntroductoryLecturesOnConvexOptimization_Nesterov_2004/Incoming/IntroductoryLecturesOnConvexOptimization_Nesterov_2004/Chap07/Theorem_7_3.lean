/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Optimization.Algorithms.Subgradient.RelativeScale
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Theorem_7_2

universe u

open ReasLib.Optimization.RelativeScaleSubgradient

/- Algorithm 7.2 uses the block solver `G`, objective `f`, starting point `x0`,
and parameters `δ`, `α`, and `γ0`. The termination witness gives the first index
`s` that passes the stopping test and the time `T = s + 1`. Each stage uses the
same block length `N`, so the total lower-level work is `T * N`. -/

-- Proof sketch: use `RelativeScaleSubgradient.stoppingIndex_min` to show that before
-- the first accepted stage the objective decays by the factor `1 / √e`, then combine the
-- resulting estimate at `T - 1` with the optimality witness `hxStar`, the lower bound
-- `α * f x0 ≤ f xStar`, and the positive initial value `0 < f x0` to obtain
-- `(T : ℝ) ≤ 1 + 2 log (1 / α)`. For the terminal value, apply the
-- source final-stage gap estimate at time `T`, use the distance bound
-- `‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar`, combine it with the source coefficient bound
-- `γ1 / γ0 ≤ √e / α`, and then use the source termination inequality for the explicit final-stage
-- lower-level step count `Nhat`. Finally multiply the per-stage block length by the stopping-time
-- bound to control the total lower-level work.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Theorem_7_3.lean
Theorem 7.3 (1). The stopping time of Algorithm 7.2 is bounded by
`1 + 2 log (1 / α)` when the initial objective value is positive. -/
#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingTime_le :
  ∀ {X : Type u} [NormedAddCommGroup X]
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 xStar : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0)
    (_ : 0 < α)
    (_ : α ≤ 1)
    (_ : 0 < f x0)
    (_ : IsMinOn f Set.univ xStar)
    (_ : α * f x0 ≤ f xStar),
    (stoppingTime hTerminate : ℝ) ≤ 1 + 2 * Real.log (1 / α))

-- Proof sketch: apply the source final-stage gap estimate at time `T`, specialized to the
-- canonical final-stage block length `RelativeScaleSubgradient.blockLength δ α`; use
-- the distance bound `‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar`, combine it with the
-- source parameter bound `γ1 / γ0 ≤ √e / α`, use `0 < f x0` together with
-- `α * f x0 ≤ f xStar` to obtain `0 < f xStar`, and then compare the resulting terminal estimate
-- with `f xStar` using the source termination inequality for that same fixed block length.

/- Theorem 7.3 (2). The final-stage estimate and parameter inequalities give
`f (x̂_T) ≤ (1 + δ) * f xStar`. -/
#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.terminal_value_le :
  ∀ {X : Type u} [NormedAddCommGroup X]
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 xStar : X} {δ α γ0 γ1 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0)
    (_ : 0 < α)
    (_ : α ≤ 1)
    (_ : 0 < δ)
    (_ : 0 < f x0)
    (_ : IsMinOn f Set.univ xStar)
    (_ : α * f x0 ≤ f xStar)
    (_ : ‖x0 - xStar‖ ≤ aPrioriRadiusEstimate f γ0 xStar)
    (_ : γ1 / γ0 ≤ Real.sqrt (Real.exp 1) / α)
    (_ :
      f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) - f xStar ≤
        (γ1 /
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) *
          ‖x0 - xStar‖)
    (_ :
      Real.sqrt (Real.exp 1) /
          (α *
            Real.sqrt
              ((blockLength δ α : ℝ) + 1)) ≤
        δ / (1 + δ)),
    f (iterate G f x0 δ α γ0 (stoppingTime hTerminate)) ≤ (1 + δ) * f xStar)

-- Proof sketch: combine the stopping-time bound from Theorem 7.3 (1), which uses `0 < f x0`,
-- with the explicit formula for `totalLowerLevelSteps`,
-- using that each stage performs
-- `RelativeScaleSubgradient.blockLength δ α` lower-level steps.

/- Theorem 7.3 (3). Multiplying the bounds for the per-stage block length
and the stopping time bounds the total number of lower-level gradient steps. -/
#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.totalLowerLevelSteps_le :
  ∀ {X : Type u} [NormedAddCommGroup X]
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 xStar : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0)
    (_ : 0 < α)
    (_ : α ≤ 1)
    (_ : 0 < δ)
    (_ : 0 < f x0)
    (_ : IsMinOn f Set.univ xStar)
    (_ : α * f x0 ≤ f xStar),
    (totalLowerLevelSteps hTerminate : ℝ) ≤
      ((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ) *
        (1 + 2 * Real.log (1 / α)))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.totalLowerLevelSteps :
  ∀ {X : Type u}
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 : X} {δ α γ0 : ℝ},
    Terminates G f x0 δ α γ0 → ℕ)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.totalLowerLevelSteps_def :
  ∀ {X : Type u}
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0),
    totalLowerLevelSteps hTerminate =
      stoppingTime hTerminate *
        blockLength δ α)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.value_le_exp_decay_before_stop :
  ∀ {X : Type u} [NormedAddCommGroup X]
    {f : X → ℝ} {G : ℕ → ℝ → X} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : Terminates G f x0 δ α γ0),
    ∀ ⦃t : ℕ⦄, t ≤ stoppingIndex hTerminate →
      f (iterate G f x0 δ α γ0 t) ≤ Real.exp (-(t : ℝ) / 2) * f x0)
