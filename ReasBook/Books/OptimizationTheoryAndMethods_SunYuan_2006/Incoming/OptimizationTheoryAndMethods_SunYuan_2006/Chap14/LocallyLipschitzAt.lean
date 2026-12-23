/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Analysis.MetricSpace.Lipschitz

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap14/LocallyLipschitzAt.lean
A map is locally Lipschitz at `x` when it is Lipschitz on a positive-radius closed ball
centered at `x`. -/
#check (_root_.LocallyLipschitzAt :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y],
    (X → Y) → X → Prop)

#check (@_root_.LocallyLipschitzAt.exists_lipschitzOnWith_closedBall :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Y} {x : X} [LocallyLipschitzAt F x],
    ∃ ε : ℝ, (0 : ℝ) < ε ∧ ∃ K : NNReal, LipschitzOnWith K F (Metric.closedBall x ε))

#check (_root_.locallyLipschitzAt_iff :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Y} {x : X},
    LocallyLipschitzAt F x ↔
      ∃ ε : ℝ, (0 : ℝ) < ε ∧ ∃ K : NNReal, LipschitzOnWith K F (Metric.closedBall x ε))

#check (_root_.locallyLipschitzAt_of_closedBall :
  ∀ {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {F : X → Y} {x : X} {K : NNReal},
    (∃ ε : ℝ, (0 : ℝ) < ε ∧ LipschitzOnWith K F (Metric.closedBall x ε)) →
      LocallyLipschitzAt F x)

variable {X : Type u} {Y : Type v} [PseudoMetricSpace X] [PseudoMetricSpace Y]
variable (F : X → Y) (x : X)

/- Local Lipschitz continuity at a point is proposition-valued. -/
#check (_root_.inferInstance : Subsingleton (LocallyLipschitzAt F x))
