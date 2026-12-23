/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_5.lean
Definition 3.5 checks the predicates for closed convex functions.

Primary domain:
- closed convex `WithTop ℝ`-valued functions on real modules, specializing to the textbook
  Euclidean setting.

Sampled owner-style declarations:
- `constrainedEpigraph`
- `ConvexOn`
- `ClosedConvexOn`
- `ClosedConvexFunction`

Closed convexity:
- `ClosedConvexOn Q f` means `Q ⊆ dom f` and the real-height constrained epigraph is closed
  and convex in the ambient product `X × ℝ`.
- `ClosedConvexFunction f` is the special case `ClosedConvexOn (dom f) f`.

Primitive data:
- `dom f`
- `constrainedEpigraph Q f`

Derived API:
- `ClosedConvexFunction`
- `ClosedConvexOn.subset_withTopEffectiveDomain`, projecting the owner field `Q ⊆ dom f`
- `ClosedConvexOn.isClosed_constrainedEpigraph`
- `ClosedConvexOn.convex_constrainedEpigraph`
- `ClosedConvexOn.convexOn_withTopRealPart`

Source/core/bridge triage:
- source-facing: `ClosedConvexOn`, `ClosedConvexFunction`
- core/canonical: `dom f`, `constrainedEpigraph`, `ConvexOn`
- bridge/view: the projection lemmas out of `ClosedConvexOn` and the textbook specialization
  `X = EuclideanSpace ℝ (Fin n)`. -/
#check (_root_.ClosedConvexOn :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X],
    Set X → (X → WithTop ℝ) → Prop)

#check (_root_.ClosedConvexFunction :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X],
    (X → WithTop ℝ) → Prop)
