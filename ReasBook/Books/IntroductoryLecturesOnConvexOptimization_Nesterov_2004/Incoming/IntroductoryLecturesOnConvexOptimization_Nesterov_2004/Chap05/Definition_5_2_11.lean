/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Algorithms.MultistageAcceleration

universe u

namespace StronglyConvexMultiStageAccelerationNotation

/- Source-facing notation for the textbook stage length `t_k`, with the ambient threshold index
`k_p` and exponent `p` explicit because they are not inferable from `k` alone. -/
scoped notation:max "t[" kp:arg "; " p:arg "]" =>
  MultistageAcceleration.stageLength kp p

end StronglyConvexMultiStageAccelerationNotation

namespace StronglyConvexMultiStageAccelerationNotation

/-- Source-facing notation for the textbook outer-stage iterate `y_k` of the multistage strategy
`(5.2.28)`, with the ambient update map and schedule parameters explicit because they are not
inferable from `k` alone. -/
scoped notation:max "y[" innerIterate:arg " | " kp:arg "; " p:arg "; " x0:arg "]" =>
  MultistageAcceleration.orbit innerIterate kp p x0

end StronglyConvexMultiStageAccelerationNotation

notation (name := legacyStoppingStagePositive)
  "one_le_of_isStronglyConvexMultiStageAccelerationStoppingStage_of_initial_not_mem" =>
    _root_.IsStronglyConvexMultiStageAccelerationStoppingStage.one_le_of_initial_not_mem

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_2_11.lean
Definition 5.2.11 identifies the stopping stage `T` of the multistage acceleration strategy
(5.2.28) as the first outer stage whose output lies in the terminal region `Q_f`.
The orbit starts at `x₀` and uses the length `t_{k+1} = ⌈k_p / 2^{k / (2p)}⌉`
for the transition from stage `k` to stage `k + 1`. The threshold index `k_p` is an input
to the schedule. The total inner work through `T` stages is the sum of their lengths.
The stopping condition is leastness in the set of stages that reach `Q_f`, so all earlier
stages lie outside that set and an initial point outside `Q_f` forces `T ≥ 1`. -/
#check (_root_.IsStronglyConvexMultiStageAccelerationStoppingStage :
  ∀ {E : Type u}, (ℕ → E → E) → Set E → ℕ → ℝ → E → ℕ → Prop)

#check (_root_.MultistageAcceleration.stageLength : ℕ → ℝ → ℕ → ℕ)

#check (_root_.one_le_stronglyConvexMultiStageAccelerationStageLength :
  ∀ {kp : ℕ}, 1 ≤ kp → ∀ (p : ℝ) (k : ℕ), 1 ≤ MultistageAcceleration.stageLength kp p k)

#check (_root_.stronglyConvexMultiStageAccelerationTotalLowerLevelIterations : ℕ → ℝ → ℕ → ℕ)

#check (_root_.MultistageAcceleration.orbit :
  ∀ {E : Type u}, (ℕ → E → E) → ℕ → ℝ → E → ℕ → E)

#check (_root_.MultistageAcceleration.orbit_zero :
  ∀ {E : Type u} (innerIterate : ℕ → E → E) (kp : ℕ) (p : ℝ) (x0 : E),
    MultistageAcceleration.orbit innerIterate kp p x0 0 = x0)

#check (_root_.MultistageAcceleration.orbit_succ :
  ∀ {E : Type u} (innerIterate : ℕ → E → E) (kp : ℕ) (p : ℝ) (x0 : E) (k : ℕ),
    MultistageAcceleration.orbit innerIterate kp p x0 (k + 1) =
      innerIterate (MultistageAcceleration.stageLength kp p k)
        (MultistageAcceleration.orbit innerIterate kp p x0 k))

#check (_root_.MultistageAcceleration.isStoppingStage_iff :
  ∀ {E : Type u} (innerIterate : ℕ → E → E) (Qf : Set E)
      (kp : ℕ) (p : ℝ) (x0 : E) (T : ℕ),
    IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T ↔
      MultistageAcceleration.orbit innerIterate kp p x0 T ∈ Qf ∧
        ∀ m : ℕ, m < T → MultistageAcceleration.orbit innerIterate kp p x0 m ∉ Qf)

#check (_root_.IsStronglyConvexMultiStageAccelerationStoppingStage.mem :
  ∀ {E : Type u} {innerIterate : ℕ → E → E} {Qf : Set E} {kp : ℕ}
      {p : ℝ} {x0 : E} {T : ℕ},
    IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T →
      MultistageAcceleration.orbit innerIterate kp p x0 T ∈ Qf)

#check (_root_.stronglyConvexMultiStageAcceleration_not_mem_of_lt_stoppingStage :
  ∀ {E : Type u} {innerIterate : ℕ → E → E} {Qf : Set E} {kp T k : ℕ}
      {p : ℝ} {x0 : E},
    IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T →
      k < T → MultistageAcceleration.orbit innerIterate kp p x0 k ∉ Qf)

#check (_root_.IsStronglyConvexMultiStageAccelerationStoppingStage.one_le_of_initial_not_mem :
  ∀ {E : Type u} {innerIterate : ℕ → E → E} {Qf : Set E} {kp T : ℕ}
      {p : ℝ} {x0 : E},
    IsStronglyConvexMultiStageAccelerationStoppingStage innerIterate Qf kp p x0 T →
      x0 ∉ Qf → 1 ≤ T)
