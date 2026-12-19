/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Calculus.TangentCone.Convex

open scoped Pointwise

universe u

/-
Lemma 3.1.18 is a source-facing item in the chapter's tangent-cone domain.

Primary domain:
- tangent cones of convex subsets of real normed spaces.

Relevant owner-style declarations sampled before refinement:
- `posTangentConeAt`
- `mem_posTangentConeAt_of_segment_subset`
- `PointedCone.hull`
- `Set.vsub_singleton`

Best owner abstraction:
- `posTangentConeAt Q xBar`

Primitive data:
- the feasible set `Q`
- the base point `xBar`

Derived API:
- the displacement set `Q -ᵥ ({xBar} : Set E)`
- the pointed conical hull `PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))`

Source/core/bridge triage:
- source-facing: the textbook feasible-direction cone at `xBar`
- core/canonical: `posTangentConeAt Q xBar`
- bridge/view: the displacement-set realization and its pointed cone hull

Mathlib's field-valued `tangentConeAt ℝ Q xBar` is a different owner abstraction from the textbook
positive cone of feasible directions; at boundary points it can be strictly larger. This source
item therefore uses the chapter's canonical owner `posTangentConeAt`. The textbook `ℝⁿ` statement
is a specialization of this real normed-space theorem.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_18.lean
The textbook case takes `Q` to be a closed convex set in ℝⁿ and `xBar ∈ frontier Q`.
Closedness ensures that this boundary point belongs to `Q`.
-/
#check (_root_.posTangentConeAt_eq_closure_pointedConeHull_vsub_singleton :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Q : Set E) (hQ_convex : Convex ℝ Q) (xBar : E) (hxBar : xBar ∈ Q),
    posTangentConeAt Q xBar =
      closure (PointedCone.hull ℝ (Q -ᵥ ({xBar} : Set E))))
