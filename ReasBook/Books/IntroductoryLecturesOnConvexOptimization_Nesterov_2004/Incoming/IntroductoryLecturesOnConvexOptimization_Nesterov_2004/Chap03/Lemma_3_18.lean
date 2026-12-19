/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_1_18

open scoped Pointwise

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_18.lean
Lemma 3.18 identifies the positive tangent cone with the closure of the conical hull of feasible
displacements.

Primary domain:
- tangent cones of convex subsets of real normed spaces.

Relevant owner-style declarations sampled before refinement:
- mathlib `posTangentConeAt`, the ambient positive tangent-cone owner;
- mathlib `mem_posTangentConeAt_of_segment_subset`, the canonical segment-based entry lemma for
  feasible displacements;
- mathlib `PointedCone.hull`, the canonical cone-hull owner for feasible directions;
- mathlib `tangentConeAt NNReal`, the underlying owner behind `posTangentConeAt`;
- mathlib `Set.vsub_singleton`, the canonical displacement-set view.

Best owner abstraction:
- `posTangentConeAt Q xBar`
- `PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))`

Primitive data:
- the feasible set `Q`;
- the base point `xBar`.

Derived API:
- `Q -ᵥ ({xBar} : Set E)`;
- `PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))`;
- the owner-shaped closure characterization
  `posTangentConeAt_eq_closure_pointedConeHull_vsub_singleton`.

Source/core/bridge triage:
- source-facing: the textbook boundary-point statement that the tangent cone is the closure of the
  conical hull of feasible displacements;
- core/canonical: mathlib's `posTangentConeAt Q xBar`;
- core/canonical: mathlib's `PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))`;
- bridge/view: the direct displacement expression `Q -ᵥ ({xBar} : Set E)`.

The direct check below uses the theorem from `ReasLib.Analysis.Calculus.TangentCone.Convex`,
available through `Lemma_3_1_18.lean`. Its hypotheses are `Convex ℝ Q` and `xBar ∈ Q`, and its
positive tangent cone `posTangentConeAt` is `tangentConeAt NNReal`. In the textbook case, `Q` is
closed and convex and `xBar ∈ frontier Q`. Closedness gives `xBar ∈ Q` by
`IsClosed.frontier_subset`.
-/
#check (_root_.posTangentConeAt_eq_closure_pointedConeHull_vsub_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (hQ_convex : Convex ℝ Q) (xBar : E) (hxBar : xBar ∈ Q),
    posTangentConeAt Q xBar =
      closure (PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))))
