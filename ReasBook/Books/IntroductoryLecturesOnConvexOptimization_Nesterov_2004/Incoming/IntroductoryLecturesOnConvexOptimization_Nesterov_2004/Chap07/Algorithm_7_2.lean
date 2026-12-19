/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_9
import ReasLib.Optimization.Algorithms.Subgradient.RelativeScale

universe u

open ReasLib.Optimization

namespace RelativeScaleSubgradientApproximationNotation

scoped notation:max "x̂[" G:arg "; " f:arg "; " x0:arg " | " δ:arg ", " α:arg ", " γ0:arg "]" =>
  ReasLib.Optimization.RelativeScaleSubgradient.iterate G f x0 δ α γ0

end RelativeScaleSubgradientApproximationNotation

open scoped RelativeScaleSubgradientApproximationNotation

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Algorithm_7_2.lean
The relative-scale subgradient trajectory repeatedly applies a block solver at the a priori radius
of the current state. Its block length is the natural floor of `(e / α²) (1 + 1 / δ)²`.
When a stage passes the comparison with factor `1 / √e`, the least such stage is the first
stopping index `s`, and the stopping time is `s + 1`. The trajectory and stopping rule require
no positivity assumptions on the scalar parameters.
-/
#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.iterate :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ),
    ℕ → X)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.blockLength :
  ∀ (δ α : ℝ),
    ℕ)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.blockLength_def :
  ∀ (δ α : ℝ),
    RelativeScaleSubgradient.blockLength δ α =
      Nat.floor (((Real.exp 1) / (α ^ (2 : ℕ))) * (1 + 1 / δ) ^ (2 : ℕ)))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingFactor :
  ℝ)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingFactor_def :
  RelativeScaleSubgradient.stoppingFactor = 1 / Real.sqrt (Real.exp 1))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.step :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (δ α γ0 : ℝ),
    X → X)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.step_apply :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (δ α γ0 : ℝ) (x : X),
    RelativeScaleSubgradient.step G f δ α γ0 x =
      G (RelativeScaleSubgradient.blockLength δ α) (aPrioriRadiusEstimate f γ0 x))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.iterate_zero :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ),
    (x̂[G; f; x0 | δ, α, γ0]) 0 = x0)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.iterate_succ :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) (t : ℕ),
    (x̂[G; f; x0 | δ, α, γ0]) (t + 1) =
      RelativeScaleSubgradient.step G f δ α γ0
        ((x̂[G; f; x0 | δ, α, γ0]) t))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingCriterion :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ) (t : ℕ),
    Prop)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.Terminates :
  ∀ {X : Type u} (G : ℕ → ℝ → X) (f : X → ℝ) (x0 : X) (δ α γ0 : ℝ),
    Prop)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingIndex :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0),
    ℕ)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingIndex_isLeast :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0),
    IsLeast
      {t : ℕ | RelativeScaleSubgradient.stoppingCriterion G f x0 δ α γ0 t}
      (RelativeScaleSubgradient.stoppingIndex hTerminate))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingIndex_spec :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0),
    f ((x̂[G; f; x0 | δ, α, γ0])
      (RelativeScaleSubgradient.stoppingIndex hTerminate + 1)) ≥
      RelativeScaleSubgradient.stoppingFactor *
        f ((x̂[G; f; x0 | δ, α, γ0])
          (RelativeScaleSubgradient.stoppingIndex hTerminate)))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingIndex_min :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0)
    {t : ℕ} (ht : t < RelativeScaleSubgradient.stoppingIndex hTerminate),
    f ((x̂[G; f; x0 | δ, α, γ0]) (t + 1)) <
      RelativeScaleSubgradient.stoppingFactor *
        f ((x̂[G; f; x0 | δ, α, γ0]) t))

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingTime :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0),
    ℕ)

#check (_root_.ReasLib.Optimization.RelativeScaleSubgradient.stoppingTime_spec :
  ∀ {X : Type u} {G : ℕ → ℝ → X} {f : X → ℝ} {x0 : X} {δ α γ0 : ℝ}
    (hTerminate : RelativeScaleSubgradient.Terminates G f x0 δ α γ0),
    f ((x̂[G; f; x0 | δ, α, γ0])
      (RelativeScaleSubgradient.stoppingTime hTerminate)) ≥
      RelativeScaleSubgradient.stoppingFactor *
        f ((x̂[G; f; x0 | δ, α, γ0])
          (RelativeScaleSubgradient.stoppingIndex hTerminate)))
