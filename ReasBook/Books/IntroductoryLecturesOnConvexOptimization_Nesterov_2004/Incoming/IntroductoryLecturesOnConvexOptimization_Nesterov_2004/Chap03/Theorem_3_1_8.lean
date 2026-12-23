/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.PointwiseSupremumOn
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5

import ReasLib.Analysis.Convex.ClosedWithTopFunction.Supremum

universe u v

open scoped WithTopConvexAnalysis

/- Theorem 3.1.8 lies in the chapter's `WithTop ℝ`-valued closed-convex pointwise-supremum
domain.

Sampled owner-style declarations in this domain:
- `pointwiseSupremumOn` and `pointwiseSupremumOn_apply` from `PointwiseSupremumOn`
- `dom` and `constrainedEpigraph` from `Definition_3_3`
- `ClosedConvexOn` from `Definition_3_1_1_5`
- `ConvexOn ℝ (dom f) (withTopRealPart f)` as the canonical convexity view behind
  `ClosedConvexOn`

Best owner abstraction:
- core/canonical owners reused from earlier chapter files:
  `pointwiseSupremumOn`, `dom`, and `ClosedConvexOn`
- bridge/view layer: the feasible-domain restriction
  `pointwiseSupremumOnEffectiveDomain Q Δ φ = Q ∩ dom (pointwiseSupremumOn Δ φ)`

Primitive data:
- the parameter subset `Δ : Set ι`
- the slice family `φ : X → ι → WithTop ℝ`
- the owner function `pointwiseSupremumOn Δ φ`

Derived API:
- `pointwiseSupremumOn_apply`
- `pointwiseSupremumOnEffectiveDomain`
- `mem_pointwiseSupremumOnEffectiveDomain_iff`
- `mem_pointwiseSupremumOnEffectiveDomain_iff_lt_top`
- `ClosedConvexOn.pointwise_sSup`

Source/core/bridge triage:
- source-facing: Theorem 3.1.8 itself, namely the closed-convexity theorem below
- core/canonical: `pointwiseSupremumOn`, `dom`, `ClosedConvexOn`
- bridge/view: `pointwiseSupremumOnEffectiveDomain`

This file reuses the generic owner `pointwiseSupremumOn`, and it does not keep a parallel
primitive notion of “finite-value domain”: that domain is derived canonically from the upstream
owner `dom` applied to `pointwiseSupremumOn Δ φ`, then intersected with the ambient feasible set
`Q`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_8.lean
Theorem 3.1.8. For a nonempty parameter set `Δ`, if every slice is closed and convex on `Q`,
then the pointwise supremum is closed and convex on its finite-value domain inside `Q`.
The constrained epigraph over that domain is the intersection of the constrained epigraphs
of the slices on `Q`. Closedness and convexity are preserved by intersections, and the
domain restriction ensures finiteness. -/
#check (_root_.ClosedConvexOn.pointwise_sSup :
    ∀ {ι : Type u} {X : Type v} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
      {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ},
      Δ.Nonempty →
      (∀ y ∈ Δ, ClosedConvexOn Q (fun x ↦ φ x y)) →
      ClosedConvexOn (pointwiseSupremumOnEffectiveDomain Q Δ φ) (pointwiseSupremumOn Δ φ))

#check (_root_.pointwiseSupremumOnEffectiveDomain :
    ∀ {ι : Type u} {X : Type v}, Set X → Set ι → (X → ι → WithTop ℝ) → Set X)

#check (_root_.mem_pointwiseSupremumOnEffectiveDomain_iff :
    ∀ {ι : Type u} {X : Type v} {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ ↔
        x ∈ Q ∧ x ∈ dom (pointwiseSupremumOn Δ φ))

#check (_root_.mem_pointwiseSupremumOnEffectiveDomain_iff_lt_top :
    ∀ {ι : Type u} {X : Type v} {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X},
      x ∈ pointwiseSupremumOnEffectiveDomain Q Δ φ ↔
        x ∈ Q ∧ pointwiseSupremumOn Δ φ x < ⊤)

#check (_root_.ClosedConvexOn.slice_le_pointwiseSupremumOn :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {y : ι},
      y ∈ Δ → φ x y ≤ pointwiseSupremumOn Δ φ x)

#check (_root_.ClosedConvexOn.pointwiseSupremumOn_le_of_forall_le :
    ∀ {ι : Type u} {X : Type v} {Δ : Set ι} {φ : X → ι → WithTop ℝ} {x : X} {t : ℝ},
      Δ.Nonempty → (∀ y ∈ Δ, φ x y ≤ t) → pointwiseSupremumOn Δ φ x ≤ t)

#check (_root_.constrainedEpigraph_pointwiseSupremumOn_eq_iInter :
    ∀ {ι : Type u} {X : Type v} {Q : Set X} {Δ : Set ι} {φ : X → ι → WithTop ℝ},
      Δ.Nonempty →
      constrainedEpigraph (pointwiseSupremumOnEffectiveDomain Q Δ φ) (pointwiseSupremumOn Δ φ) =
        ⋂ y : Δ, constrainedEpigraph Q (fun x ↦ φ x y))
