/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import ReasLib.Optimization.Optimality.FeasibleDirection

open Filter
open scoped Topology

universe u

-- Semantic recall hits verified for this item: mathlib's canonical infinitesimal-set owner is
-- `tangentConeAt`, and `mem_tangentConeAt_of_segment_subset` shows the expected bridge from small
-- feasible segments. This source item is kept as the faithful ray-based predicate and its
-- associated set of directions.

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap08/Definition_8_2_1.lean
Chapter08 Definition 8.2.1 (1): a vector `d` is a feasible direction of `X` at `xStar` when
`d ≠ 0` and there exists `δ > 0` such that `xStar + t • d ∈ X` for every
`t ∈ Set.Icc (0 : ℝ) δ`. The source-side condition `xStar ∈ X` is then automatic by taking
`t = 0`.
-/
#check (_root_.IsFeasibleDirectionAt :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], Set E → E → E → Prop)

/- Chapter08 Definition 8.2.1 (2): `feasibleDirections xStar X` is the set of all feasible
directions of `X` at `xStar`. -/
#check (_root_.feasibleDirections :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E], E → Set E → Set E)

#check (_root_.isFeasibleDirectionAt_iff :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (X : Set E) (xStar d : E),
    IsFeasibleDirectionAt X xStar d ↔
      d ≠ 0 ∧ ∃ δ > 0, ∀ t ∈ Set.Icc (0 : ℝ) δ, xStar + t • d ∈ X)

#check (_root_.IsFeasibleDirectionAt.mem :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {X : Set E} {xStar d : E},
    IsFeasibleDirectionAt X xStar d → xStar ∈ X)

#check (_root_.IsFeasibleDirectionAt.eventually_mem_nhdsWithin :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] {X : Set E} {xStar d : E},
    IsFeasibleDirectionAt X xStar d →
      ∀ᶠ t : ℝ in nhdsWithin 0 (Set.Ici 0), xStar + t • d ∈ X)

#check (_root_.mem_feasibleDirections_iff :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] (xStar d : E) (X : Set E),
    d ∈ feasibleDirections xStar X ↔ IsFeasibleDirectionAt X xStar d)

#check (_root_.IsFeasibleDirectionAt.mem_tangentConeAt :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    {X : Set E} {xStar d : E}, IsFeasibleDirectionAt X xStar d → d ∈ tangentConeAt ℝ X xStar)

#check (_root_.feasibleDirections_subset_tangentConeAt :
  ∀ {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [ContinuousSMul ℝ E]
    (xStar : E) (X : Set E), feasibleDirections xStar X ⊆ tangentConeAt ℝ X xStar)
