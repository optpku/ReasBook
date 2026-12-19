/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Topology.MetricSpace.Interior

variable {E : Type*} [PseudoMetricSpace E]

/- Definition 3.59 lies in the chapter's interior-ball / interior-nonemptiness domain.

Sampled owner-style declarations:
- `ball`, the metric owner of fixed-radius open balls;
- `mem_ball_self`, which derives center membership from positive radius;
- `mem_interior`, the canonical owner theorem for membership in `interior Q`;
- `Metric.exists_ball_subset_iff_interior_nonempty`, the equivalence between positive-radius
  ball containment and the predicate `(interior Q).Nonempty`.

Best owner abstraction:
- `(interior Q).Nonempty` expresses the interior-ball condition with no specified radius;
- Definition 3.59 is still source-facing because it adds genuine data, namely a specified radius
  `ρ`, so the public definition should remain the explicit radius-`ρ` ball-containment predicate;
- the Euclidean textbook case is just the specialization of this metric owner to `E = ℝⁿ`, so no
  separate Euclidean-only wrapper is needed.

Primitive data:
- the radius positivity `0 < ρ`;
- a center `xBar`;
- the inclusion `ball xBar ρ ⊆ Q`.

Derived API:
- the center belongs to `Q`;
- `Q` has nonempty interior. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_59.lean
Definition 3.59: a set `Q` satisfies the interior ball condition with parameter `ρ` when `ρ`
is positive and `Q` contains an open ball of radius `ρ`. In the textbook Euclidean setting, this
is exactly the interior Euclidean ball condition on `Q ⊆ ℝⁿ`. -/
#check (_root_.Set.SatisfiesInteriorBallCondition : Set E → ℝ → Prop)

#check (_root_.Set.SatisfiesInteriorBallCondition.interior_nonempty :
  ∀ {Q : Set E} {ρ : ℝ}, Q.SatisfiesInteriorBallCondition ρ → (interior Q).Nonempty)
