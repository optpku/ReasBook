/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Definition_2_4

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap02/Lemma_2_1.lean
Lemma 2.1 lies in the first-order convex-analysis function-class domain for the source-facing
class `𝓕¹(Q)`.

Sampled owner-style declarations:
- mathlib `ContDiffOn.const_smul`
- mathlib `ConvexOn.smul`
- mathlib `ConvexOn.add`
- `ConvexC1On` in `ReasLib.Analysis.Convex.ContDiff`

Best owner abstraction:
- `ConvexC1On`, the predicate for the source class `𝓕¹(Q)`.

Primitive data:
- the feasible set `Q`
- the objective functions `f₁`, `f₂`
- the owner hypotheses `ConvexC1On Q f₁` and `ConvexC1On Q f₂`

Derived API:
- owner closure under nonnegative scalar multiplication and addition
- the weighted-sum closure theorem `ConvexC1On.nonneg_combo`

Source/core/bridge triage:
- source-facing: the textbook closure of `𝓕¹(Q)` under nonnegative linear combinations
- core/canonical: `ConvexC1On.nonneg_combo`
- bridge/view: the notation `𝓕¹(Q)` in `Definition_2_4` as the set of functions satisfying the predicate
-/
#check (_root_.ConvexC1On.nonneg_combo :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Q : Set E} {f₁ f₂ : E → ℝ},
    ConvexC1On Q f₁ → ConvexC1On Q f₂ →
    ∀ {α β : ℝ}, 0 ≤ α → 0 ≤ β → ConvexC1On Q (α • f₁ + β • f₂))
