/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_3
import ReasLib.Analysis.Convex.ClosedWithTopFunction

universe u

open scoped WithTopConvexAnalysis

/- Definition 3.1.1.5 lives in the chapter's `WithTop`-valued convex-analysis API.

Primary domain:
- closed convex extended-real-valued functions on real topological modules, specializing to the
  textbook `ℝⁿ` setting.

Sampled owner-style declarations in this domain:
- `withTopEffectiveDomain`, `withTopRealPart`, `constrainedEpigraph` from `Definition_3_3`
- mathlib `ConvexOn`
- mathlib `convexOn_iff_convex_epigraph`

Owner abstraction:
- source-facing owner: `ClosedConvexOn Q f`
- core/canonical convexity view: `ConvexOn ℝ Q (withTopRealPart f)`
- primitive bridge data: `dom f` and `constrainedEpigraph Q f`

Primitive data:
- the domain inclusion `Q ⊆ dom f`
- the closedness of `constrainedEpigraph Q f`
- the convexity of `constrainedEpigraph Q f`

Derived API:
- `constrainedEpigraph_eq_epigraph_withTopRealPart`
- the projection lemmas out of `ClosedConvexOn`
- `ClosedConvexOn.convexOn_withTopRealPart`
- `ClosedConvexOn.convex`
- `ClosedConvexFunction f` as the special case `Q = dom f`

Source/core/bridge triage:
- source-facing: `ClosedConvexOn`, `ClosedConvexFunction`
- core/canonical: `withTopEffectiveDomain`, `constrainedEpigraph`, `ConvexOn`
- bridge/view: `constrainedEpigraph_eq_epigraph_withTopRealPart`, the projection lemmas, and the
  `ConvexOn` consequences on `dom f`

This file therefore reuses the owner effective-domain abstraction directly instead of keeping a
parallel set-level presentation, while exposing the canonical `ConvexOn` owner view as derived
API rather than storing it as parallel primitive data. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_1_5.lean
Definition 3.1.1.5, generalized from the textbook `ℝⁿ` setting: an `ℝ ∪ {+∞}`-valued
function is closed and convex on `Q` when `Q ⊆ dom f` and its constrained epigraph is a closed
convex subset of `X × ℝ`. -/
#check (_root_.ClosedConvexOn :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X],
    Set X → (X → WithTop ℝ) → Prop)

#check (_root_.constrainedEpigraph_eq_epigraph_withTopRealPart :
  ∀ {X : Type u} {Q : Set X} {f : X → WithTop ℝ},
    Q ⊆ dom f →
      constrainedEpigraph Q f = {p : X × ℝ | p.1 ∈ Q ∧ withTopRealPart f p.1 ≤ p.2})

#check (_root_.ClosedConvexOn.subset_withTopEffectiveDomain :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ}, ClosedConvexOn Q f → Q ⊆ dom f)

#check (_root_.ClosedConvexOn.isClosed_constrainedEpigraph :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ},
    ClosedConvexOn Q f → IsClosed (constrainedEpigraph Q f))

#check (_root_.ClosedConvexOn.convex_constrainedEpigraph :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ},
    ClosedConvexOn Q f → Convex ℝ (constrainedEpigraph Q f))

#check (_root_.ClosedConvexOn.convexOn_withTopRealPart :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ},
    ClosedConvexOn Q f → ConvexOn ℝ Q (withTopRealPart f))

#check (_root_.ClosedConvexOn.convex :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {Q : Set X} {f : X → WithTop ℝ}, ClosedConvexOn Q f → Convex ℝ Q)

#check (_root_.ClosedConvexOn.restrict :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} {Q Q₁ : Set X},
    ClosedConvexOn Q f → IsClosed Q₁ → Convex ℝ Q₁ → Q₁ ⊆ Q → ClosedConvexOn Q₁ f)

#check (_root_.ClosedConvexFunction :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X],
    (X → WithTop ℝ) → Prop)
