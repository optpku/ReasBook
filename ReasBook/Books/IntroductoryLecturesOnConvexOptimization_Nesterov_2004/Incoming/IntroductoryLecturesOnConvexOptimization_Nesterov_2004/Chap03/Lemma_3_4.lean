/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_1_5
import ReasLib.Analysis.Convex.Continuous

open scoped WithTopConvexAnalysis

/-
Historical context and proof sketch. Lemma 3.4 lies in the chapter's univariate closed-convex continuity domain.

Primary domain:
- relative continuity of univariate closed convex `WithTop ℝ`-valued functions on their effective
  domain.

Sampled owner-style declarations:
- `dom f`, `withTopRealPart` from `Definition_3_3`
- `ClosedConvexFunction` from `Definition_3_1_1_5`
- mathlib `continuousWithinAt_iff_continuousAt_restrict`
- mathlib `continuous_iff_seqContinuous`
- mathlib `ConvexOn.continuousOn`

Best owner abstraction:
- `ClosedConvexFunction`, with `dom f` and `withTopRealPart f` as the canonical derived
  domain/view data.

Primitive data:
- the effective domain `dom f`
- the finite real representative `withTopRealPart f`
- the owner hypothesis `ClosedConvexFunction f`

Derived API:
- `ClosedConvexFunction.continuousOn_effectiveDomain_one_dimensional`

Source/core/bridge triage:
- source-facing: continuity of the finite-value representative on the effective domain
- core/canonical: `ClosedConvexFunction`
- bridge/view: restriction to the effective-domain subtype used to express relative continuity

The source-facing continuity theorem is the main public entry in this file. The sequential limit
reformulation carried no downstream use in the chapter, so the file keeps only the owner theorem
instead of exporting a second bridge statement.

The original proof sketch was to restrict `withTopRealPart f` to the effective-domain subtype. The one-dimensional
closed-convex argument gives sequential continuity there, and metric-space sequential continuity
upgrades to continuity on the subtype. Translating back yields continuity on the effective
domain.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_4.lean
Lemma 3.4 states that any univariate closed convex function is continuous on its effective domain.
-/
#check (_root_.ClosedConvexFunction.continuousOn_withTopRealPart :
  ∀ {f : ℝ → WithTop ℝ}, ClosedConvexFunction f →
    ContinuousOn (withTopRealPart f) (dom f))
