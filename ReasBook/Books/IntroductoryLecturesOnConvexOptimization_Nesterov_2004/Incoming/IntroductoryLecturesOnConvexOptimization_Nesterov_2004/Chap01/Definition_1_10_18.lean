/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.Barrier

open Set

universe u

/- Primary domain: barrier predicates for continuous real-valued functions on the interior of a
closed subset of a topological space.

Sampled owner-style declarations in the same domain:
* `C(interior 𝓕, ℝ)`, the canonical owner for continuous maps on the intrinsic domain;
* `TopologicalSpace.Closeds α`, the canonical mathlib owner for closed subsets;
* `liftedConeLogSumExpBarrier_restriction_isBarrierFunctionOn` in `Chap05/Theorem_5_4_7_7`,
  which expresses the same frontier growth condition after passing to the normalization-nesterovHyperplane
  relative ambient space;
* `IsSelfConcordantBarrierOnWith dom ν F` in `Chap05/Definition_5_3_2`, which keeps the owner
  function central and pushes auxiliary assumptions into parent structure data.

Best owner abstraction:
* source-facing: `IsBarrierFunctionOn 𝓕 F`;
* core/canonical: the bundled owner map `F : C(interior 𝓕, ℝ)`;
* bridge/view: the closed-set hypothesis should be carried canonically as a parent assumption,
  not repeated as a bespoke field, while the interior nonemptiness and frontier-divergence data
  remain part of the source-facing notion.

Primitive data:
* `Fact (IsClosed 𝓕)`;
* `(interior 𝓕).Nonempty`;
* the frontier growth condition for the owner map.

Derived API:
* `hF.isClosed : IsClosed 𝓕`;
* `hF.interior_ne_empty : interior 𝓕 ≠ ∅`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap01/Definition_1_10_18.lean
Nesterov, Definition 1.10.18 (barrier functions).
-/
#check (_root_.IsBarrierFunctionOn :
  ∀ {α : Type u} [TopologicalSpace α] (𝓕 : Set α), C(interior 𝓕, ℝ) → Prop)

#check (_root_.IsBarrierFunctionOn.isClosed :
  ∀ {α : Type u} [TopologicalSpace α] {𝓕 : Set α} {F : C(interior 𝓕, ℝ)},
    IsBarrierFunctionOn 𝓕 F → IsClosed 𝓕)

#check (_root_.IsBarrierFunctionOn.interior_ne_empty :
  ∀ {α : Type u} [TopologicalSpace α] {𝓕 : Set α} {F : C(interior 𝓕, ℝ)},
    IsBarrierFunctionOn 𝓕 F → interior 𝓕 ≠ ∅)
