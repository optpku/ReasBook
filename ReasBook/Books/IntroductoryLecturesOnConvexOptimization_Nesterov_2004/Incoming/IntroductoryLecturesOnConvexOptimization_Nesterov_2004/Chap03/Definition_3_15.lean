/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5_3
import ReasLib.Analysis.Convex.NormalCone.Sublevel

-- Declarations for this item will be appended below by the statement pipeline.

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_15.lean
Definition 3.15 is a bridge/view item in the chapter's convex-analysis normal-cone API.

Primary domain:
- convex analysis of extended-real-valued functions on Euclidean space.

Relevant owner-style declarations sampled before refinement:
- `Nesterov.extendedRealEffectiveDomain`
- the source-facing sublevel set `{x ∈ dom f | f x ≤ f x0}`
- `normalCone`
- `neg_mem_inwardNormalCone_sublevel_iff`

Best owner abstraction:
- `normalCone`

Primitive data:
- the finite-value domain `Nesterov.extendedRealEffectiveDomain f`
- the level set `{x ∈ dom f | f x ≤ f x0}`

Derived API:
- the bridge theorem `neg_mem_inwardNormalCone_sublevel_iff`

Source/core/bridge triage:
- source-facing: the textbook level-set inequality at `x0`
- core/canonical: `normalCone`
- bridge/view: `neg_mem_inwardNormalCone_sublevel_iff`

This file checks the sublevel-set specialization of the inward normal-cone membership law. -/
#check (_root_.neg_mem_inwardNormalCone_sublevel_iff :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
    {f : V → EReal} {x0 g : V},
    (-g) ∈ inwardNormalCone {x | x ∈ finite_domain f ∧ f x ≤ f x0} x0 ↔
      ∀ ⦃x : V⦄, x ∈ finite_domain f → f x ≤ f x0 → 0 ≤ inner ℝ g (x0 - x))
