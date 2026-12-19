/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5_4
import ReasLib.Analysis.Convex.Subdifferential.WithTop

universe u

/- Definition 3.1.6 uses the common regular subdifferential.

Primary domain:
- convex analysis of extended-real-valued functions on real inner-product spaces.

Sampled owner-style declarations:
- `subdifferential`, the pointwise owner for subgradients
- `commonRegularSubdifferential`, the canonical owner for the intersection of pointwise
  subdifferentials over a set
- `mem_commonRegularSubdifferential_iff`, the membership bridge for that owner

Best owner abstraction:
- `commonRegularSubdifferential`

Primitive data inside the owner abstraction:
- an extended-real-valued function `f`
- a set `X`

Derived API:
- the textbook notation `∂̂ f(X)`
- the membership expansion `g ∈ ∂̂ f(X) ↔ ∀ x ∈ X, g ∈ ∂ f(x)`

Source/core/bridge triage:
- source-facing: the epigraph facet of `X` with respect to `f`
- core/canonical: `commonRegularSubdifferential f X`
- bridge/view: `mem_commonRegularSubdifferential_iff`

The textbook defines the epigraph facet for a closed convex set `X ⊆ dom f`, but those extra
hypotheses are not primitive data for the underlying owner. This file therefore reuses the
existing common-subdifferential owner directly rather than introducing a new synonym or keeping a
Euclidean-coordinate wrapper. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_1_6.lean
Definition 3.1.6: for a closed convex set `X ⊆ dom f`, the epigraph facet of `X` with respect
to `f` is the common regular subdifferential `∂̂ f(X) = ⋂ x ∈ X, ∂ f(x)`. -/
#check (@_root_.commonRegularSubdifferential :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V],
    (V → WithTop ℝ) → Set V → Set V)

/- Membership in the epigraph facet means belonging to every pointwise subdifferential
`∂ f(x)` for `x ∈ X`. -/
#check (@_root_.mem_commonRegularSubdifferential_iff :
  ∀ {V : Type u} [SeminormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → WithTop ℝ} {X : Set V} {g : V},
    g ∈ commonRegularSubdifferential f X ↔
      ∀ x ∈ X, g ∈ WithTopConvexAnalysis.subdifferential f x)
