/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Topology.MetricSpace.Holder

open scoped Topology NNReal ENNReal

universe u v

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap01/Definition_1_2_20.lean
Chapter01 Definition 1.2.20 (1): in the textbook special case `F : D ⊆ ℝⁿ → ℝᵐ`,
`F` is Hölder continuous on `D` if there exist `γ ≥ 0` and `p ∈ (0, 1]` such that `F`
is `(γ, p)`-Hölder on `D`. The formalization is stated for arbitrary pseudoemetric spaces,
since only the metric structure is used. -/
#check (@_root_.HolderContinuousOn : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y], Set X → (X → Y) → Prop)

#check (@_root_.holderContinuousOn_iff : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y},
    HolderContinuousOn D F ↔
      ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧ HolderOnWith γ p F D)

#check (@_root_.instDecidableHolderContinuousOn : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (D : Set X) (F : X → Y),
    Decidable (HolderContinuousOn D F))

#check (@_root_.LipschitzOnWith.holderContinuousOn : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y} {γ : ℝ≥0},
    LipschitzOnWith γ F D → HolderContinuousOn D F)

#check (@_root_.HolderContinuousOn.continuousOn : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y},
    HolderContinuousOn D F → ContinuousOn F D)

/- When `p = 1`, the Hölder condition is exactly the usual `γ`-Lipschitz condition on `D`; this
is the existing mathlib theorem `holderOnWith_one`. -/
#check (@_root_.holderOnWith_one : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {γ : ℝ≥0} {F : X → Y} {D : Set X},
    HolderOnWith γ 1 F D ↔ LipschitzOnWith γ F D)

/- Chapter01 Definition 1.2.20 (2): in the textbook special case `F : D ⊆ ℝⁿ → ℝᵐ`,
`F` is Hölder continuous at `x ∈ D` if there exist `γ ≥ 0`, `p ∈ (0, 1]`, and a neighborhood of
`x` within `D` on which `F` is `(γ, p)`-Hölder. The formalization is stated for arbitrary
pseudoemetric spaces, since only the metric structure is used. -/
#check (@_root_.HolderContinuousWithinAt : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y], Set X → (X → Y) → X → Prop)

#check (@_root_.holderContinuousWithinAt_iff : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y} {x : X},
    HolderContinuousWithinAt D F x ↔
      x ∈ D ∧
        ∃ γ : ℝ≥0, ∃ p : ℝ≥0, p ∈ Set.Ioc (0 : ℝ≥0) 1 ∧
          ∃ s : Set X, s ∈ 𝓝[D] x ∧ HolderOnWith γ p F s)

#check (@_root_.instDecidableHolderContinuousWithinAt : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] (D : Set X) (F : X → Y) (x : X),
    Decidable (HolderContinuousWithinAt D F x))

#check (@_root_.HolderContinuousWithinAt.continuousWithinAt : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y} {x : X},
    HolderContinuousWithinAt D F x → ContinuousWithinAt F D x)

#check (@_root_.HolderContinuousOn.holderContinuousWithinAt : ∀ {X : Type u} {Y : Type v}
  [PseudoEMetricSpace X] [PseudoEMetricSpace Y] {D : Set X} {F : X → Y} {x : X},
    HolderContinuousOn D F → x ∈ D → HolderContinuousWithinAt D F x)
