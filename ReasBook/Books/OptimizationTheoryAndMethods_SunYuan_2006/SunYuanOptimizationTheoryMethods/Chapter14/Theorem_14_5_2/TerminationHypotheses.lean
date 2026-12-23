/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Analysis.Convex.Function
import SunYuanOptimizationTheoryMethods.Chapter14.Algorithm_14_5_1

noncomputable section

section

variable {n : ℕ}

open Chapter14

/-- The common Chapter 14.5.2/14.5.4 finite-termination hypotheses: `objective` is convex,
`U` is an open neighborhood of the initial sublevel set, every subgradient on `U` has norm at
most `C`, and the shifted iterate-value sequence is bounded below. -/
def Chapter14.HasOpenSublevelTerminationHypotheses
    (objective : Chapter14.Point n → ℝ)
    (initialPoint : Chapter14.Point n)
    (shiftedIterate : ℕ → Chapter14.Point n)
    (C : ℝ)
    (U : Set (Chapter14.Point n)) : Prop :=
  ConvexOn ℝ Set.univ objective ∧
    IsOpen U ∧
      objective ⁻¹' Set.Iic (objective initialPoint) ⊆ U ∧
        (∀ ⦃z ξ : Chapter14.Point n⦄,
          z ∈ U →
          IsSubgradientAt objective z ξ →
            ‖ξ‖ ≤ C) ∧
        BddBelow (Set.range (objective ∘ shiftedIterate))

/-- Unfolding `HasOpenSublevelTerminationHypotheses objective initialPoint shiftedIterate C U`
gives the Chapter 14.5.2/14.5.4 convexity, open-sublevel-set, bounded-subgradient, and
shifted-value lower-bound hypotheses. -/
theorem Chapter14.hasOpenSublevelTerminationHypotheses_iff
    (objective : Chapter14.Point n → ℝ)
    (initialPoint : Chapter14.Point n)
    (shiftedIterate : ℕ → Chapter14.Point n)
    (C : ℝ)
    (U : Set (Chapter14.Point n)) :
    Chapter14.HasOpenSublevelTerminationHypotheses
        objective initialPoint shiftedIterate C U ↔
      ConvexOn ℝ Set.univ objective ∧
        IsOpen U ∧
          objective ⁻¹' Set.Iic (objective initialPoint) ⊆ U ∧
            (∀ ⦃z ξ : Chapter14.Point n⦄,
              z ∈ U →
              IsSubgradientAt objective z ξ →
                ‖ξ‖ ≤ C) ∧
            BddBelow (Set.range (objective ∘ shiftedIterate)) :=
  Iff.rfl

end
