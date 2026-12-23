/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_1_1
import ReasLib.Optimization.Constraints.SublevelFeasibility

universe u v

open Set
open scoped LevelSetNotation

/-
Assumption 4.4.2 lies in the order/topological sublevel-set domain.

Sampled owner-style declarations:
* `Definition_1_4_8`, which already owns the level-set notation `𝓛[f](τ)` together with the
  atomic companions `mem_levelSet_iff` and `levelSet_eq_setOf`
* `Definition_4_1_1`, the Chapter 4 recall of that same owner surface
* mathlib `Set.Iic`, the canonical lower interval whose preimage defines `𝓛[f](τ)`
* `HasUniformDualNondegeneracyOnInitialSublevelSet` in `Assumption_4_4_3`, the nearby Chapter 4
  source-facing owner that specializes the same sublevel-set surface to the modified
  Gauss--Newton merit function

Best owner abstraction:
* source-facing: `IsSufficientlyLargeFeasibleSetAt f 𝓕 x₀`
* core/canonical: `x₀ ∈ interior 𝓕 ∧ 𝓛[f]((f x₀)) ⊆ 𝓕`
* bridge/view: `levelSet_eq_setOf f (f x₀)`

Primitive data:
* the feasible set `𝓕`
* the base point `x₀`
* the preorder-valued objective `f : E → α`
* the interior condition `x₀ ∈ interior 𝓕`
* containment of the canonical initial sublevel set `𝓛[f]((f x₀))` in `𝓕`

Derived API:
* the interior-membership projection
* the owner-level sublevel-set inclusion
* the whole-space specialization, where the assumption is automatic

The shared predicate expresses the full conjunction using the preimage of the weak lower
interval. The chapter notation denotes that same sublevel set.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Assumption_4_4_2.lean
Assumption 4.4.2: a feasible set `𝓕` is sufficiently large with respect to `x₀` for the
objective `f` when `x₀ ∈ interior 𝓕` and the sublevel set `𝓛[f]((f x₀))` is contained in
`𝓕`. -/
#check (@_root_.IsSufficientlyLargeFeasibleSetAt :
  ∀ {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α],
    (f : E → α) → (𝓕 : Set E) → (x0 : E) → Prop)

#check (@_root_.IsSufficientlyLargeFeasibleSetAt.univ :
  ∀ {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α] (f : E → α) (x0 : E),
    IsSufficientlyLargeFeasibleSetAt f Set.univ x0)

#check (@_root_.IsSufficientlyLargeFeasibleSetAt.mem_interior :
  ∀ {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α]
    {f : E → α} {𝓕 : Set E} {x0 : E},
    IsSufficientlyLargeFeasibleSetAt f 𝓕 x0 → x0 ∈ interior 𝓕)

#check (@_root_.IsSufficientlyLargeFeasibleSetAt.levelSet_subset :
  ∀ {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α]
    {f : E → α} {𝓕 : Set E} {x0 : E},
    IsSufficientlyLargeFeasibleSetAt f 𝓕 x0 → 𝓛[f]((f x0)) ⊆ 𝓕)

#check (@_root_.IsSufficientlyLargeFeasibleSetAt.mem :
  ∀ {E : Type u} [TopologicalSpace E] {α : Type v} [Preorder α]
    {f : E → α} {𝓕 : Set E} {x0 : E},
    IsSufficientlyLargeFeasibleSetAt f 𝓕 x0 → x0 ∈ 𝓕)
