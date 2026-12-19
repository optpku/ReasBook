/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_8

universe u v

open scoped LevelSetNotation

/-
Definition 4.1.1 lies in the order/set-theoretic sublevel-set domain.

Sampled owner-style declarations:
- Chapter 1's `Definition_1_4_8`, which provides the scoped level-set notation `𝓛[f](α)`
- `ReasLib.Order.Sublevel`, which owns the membership and set-builder theorems
- mathlib `Set.Iic`
- mathlib `Set.preimage`
- mathlib `Set.mem_Iic`

Best owner abstraction:
- source-facing: the lower level set `𝓛[f](α)` of `f`
- core/canonical: `(f ⁻¹' Set.Iic α : Set E)`
- bridge/view: `levelSet_eq_setOf`

Source/core/bridge triage:
- source-facing: Definition 4.1.1's lower level set `𝓛[f](α)`
- core/canonical: the lower-interval preimage `(f ⁻¹' Set.Iic α : Set E)`
- bridge/view: `mem_levelSet_iff` and `levelSet_eq_setOf`

Primitive data:
- a function `f : E → ℝ`
- a level `α : ℝ`

Derived API:
- `mem_levelSet_iff`
- `levelSet_eq_setOf`

The checks below use Chapter 1's notation and the canonical sublevel-set theorems from
`ReasLib.Order.Sublevel`.
-/

/- Definition 4.1.1 reuses the imported pointwise and set-builder companion facts directly. -/
#check (@_root_.mem_levelSet_iff : ∀ {E : Type u} {α : Type v} [Preorder α]
    {f : E → α} {a : α} {x : E}, x ∈ f ⁻¹' Set.Iic a ↔ f x ≤ a)

#check (@_root_.levelSet_eq_setOf : ∀ {E : Type u} {α : Type v} [Preorder α]
    (f : E → α) (a : α), f ⁻¹' Set.Iic a = {x | f x ≤ a})

section

variable {E : Type u}
variable (f : E → ℝ) (α : ℝ) (x₀ : E)
variable {x : E}

#check (𝓛[f](α) : Set E)

#check (show x ∈ 𝓛[f](α) ↔ f x ≤ α from mem_levelSet_iff)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_1_1.lean
Definition 4.1.1: the lower level set of `f` at level `α` is `𝓛[f](α)`,
equivalently `{x | f x ≤ α}`. -/
#check (_root_.levelSet_eq_setOf f α : (𝓛[f](α) : Set E) = {x : E | f x ≤ α})

#check (_root_.levelSet_eq_setOf f (f x₀) : (𝓛[f]((f x₀)) : Set E) = {x : E | f x ≤ f x₀})

end
