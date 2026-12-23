/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import ReasLib.Analysis.Convex.ClosedWithTopFunction

/- Theorem 3.1.1.4 lies in the chapter's closed-convex-function domain.

Primary domain:
- closed convex `WithTop ℝ`-valued functions on real topological modules.

Sampled owner-style declarations:
- `ClosedConvexOn` and `ClosedConvexFunction` in `Definition_3_1_1_5`
- `ClosedConvexOn.isClosed_constrainedEpigraph`
- `ClosedConvexOn.convex_constrainedEpigraph`
- `constrainedEpigraph` in `Definition_3_3`

Best owner abstraction:
- `ClosedConvexFunction f`

Primitive data:
- the effective domain `withTopEffectiveDomain f`
- the closedness and convexity of the constrained epigraph packaged by
  `ClosedConvexFunction f`

Derived API:
- the closedness and convexity of the real sublevel sets `{x | f x ≤ β}`

Source/core/bridge triage:
- source-facing: Theorem 3.1.1.4 itself, the sublevel-set consequence of closed convexity
- core/canonical: `ClosedConvexFunction`
- bridge/view: `constrainedEpigraph`

This item is therefore kept at the owner-theorem layer and reduced to the actual source-facing
sublevel-set statement, without introducing separate set owners or additional minimizer/existence
results under the numbered theorem. -/

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_1_1_4.lean
Theorem 3.1.1.4. Every real sublevel set of a closed convex function is closed and convex. -/
#check (_root_.ClosedConvexFunction.isClosed_convex_sublevelSet :
  ∀ {X : Type u} [TopologicalSpace X] [AddCommMonoid X] [Module ℝ X]
    {f : X → WithTop ℝ} (hf : ClosedConvexFunction f) (β : ℝ),
    IsClosed {x | f x ≤ (β : WithTop ℝ)} ∧ Convex ℝ {x | f x ≤ (β : WithTop ℝ)})
