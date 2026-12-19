/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Topology.MetricSpace.Interior

variable {E : Type*} [PseudoMetricSpace E]

/- This item lies in the chapter's interior-point domain.

Sampled owner-style declarations:
- `interior`, the canonical topological operation giving the interior of a set;
- `mem_interior`, the owner theorem exposing interior membership by an open subset;
- `Metric.mem_nhds_iff`, the metric-space owner theorem turning neighborhood membership into
  contained-ball data;
- `exists_ball_subset_effectiveDomain_of_mem_interior` in `Theorem_3_1_11`, the chapter's earlier
  source-facing effective-domain specialization of the same topological owner abstraction;
- `exists_hard_feasibility_problem_for_short_separation_oracle_algorithms` in `Theorem_3_49`,
  whose hard-instance conclusion reuses the same owner predicate downstream in the chapter.

Best abstraction triage:
- source-facing: the canonical interior-nonemptiness predicate attached to `S`;
- core/canonical: `(interior S).Nonempty`;
- bridge/view: `Metric.exists_ball_subset_iff_interior_nonempty`, identifying the textbook
  interior-ball formulation with the owner predicate.

Primitive data:
- the set `S ⊆ E`.

Derived API:
- the textbook interior-ball existential, derived from metric openness of `interior S`;
- center membership in `S`, derived from `0 < ε` and `Metric.ball xStar ε ⊆ S`;
- the bridge equivalence between the textbook ball condition and the owner predicate.

Source/core/bridge triage:
- source-facing: `(interior S).Nonempty`;
- core/canonical: `interior`;
- bridge/view: `Metric.exists_ball_subset_iff_interior_nonempty`.

The equivalence uses `mem_interior_iff_mem_nhds` to identify interior points and
`Metric.mem_nhds_iff` to express metric neighborhoods by contained positive-radius balls. -/

section

variable (S : Set E)

/- Definition 3.50: a set satisfies the interior ball assumption exactly when it has a nonempty
interior. The textbook Euclidean-ball formulation is the special case of this equivalence in
Euclidean space.
-/
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_50.lean: source entry -/
#check (Metric.exists_ball_subset_iff_interior_nonempty S :
  (∃ x : E, ∃ r > (0 : ℝ), Metric.ball x r ⊆ S) ↔ (interior S).Nonempty)

end
