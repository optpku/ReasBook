/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_1
import ReasLib.Analysis.MetricSpace.PointwiseGrowth

universe u

open scoped PointwiseGrowthFunction

/- Proposition 3.34 lies in the chapter's pointwise-growth / local-modulus domain.

Primary mathematical domain:
- supremal growth profiles of a real-valued function around a base point on a metric space.

Sampled owner-style declarations:
- `pointwiseGrowthFunction` in `Lemma_3_2_1`, the chapter owner for `ω_f(xBar; t)`;
- `pointwiseGrowthFunction_eq_zero_of_neg` in `Lemma_3_2_1`, the owner negative-radius
  simplification;
- `sub_le_pointwiseGrowthFunction_of_localizationMeasure` in `Lemma_3_2_1`, the first comparison
  theorem derived from the same owner;
- `bestFunctionValueGapUpTo_le_modulusAtBestRadius` in `Lemma_3_2_2`, a downstream theorem that
  consumes a monotone modulus owner directly.

Best owner abstraction:
- `pointwiseGrowthFunction`

Primitive data:
- a real-valued function `f : X → ℝ`;
- a base point `xBar : X`;
- a radius parameter `t : ℝ`.

Derived API:
- the nonpositive-radius vanishing formula;
- monotonicity in the radius parameter;
- the pointwise increment bound at radius `dist x xBar`.

Source/core/bridge triage:
- source-facing: Proposition 3.34's three elementary facts about the textbook growth profile
  `ω_f(xBar; t)`;
- core/canonical: `pointwiseGrowthFunction`;
- bridge/view: the radius-zero simplification and the closed-ball membership
  `x ∈ Metric.closedBall xBar (dist x xBar)`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_34.lean
Proposition 3.34 (1). The pointwise growth function vanishes at nonpositive radii.
-/
#check (@_root_.pointwiseGrowthFunction_eq_zero_of_nonpos :
  ∀ {X : Type u} [MetricSpace X] (f : X → ℝ) (xBar : X) (t : ℝ),
    t ≤ 0 → ω[f; xBar] t = 0)

/- Proposition 3.34 (2). The pointwise growth function is monotone in the radius. -/
#check (@_root_.pointwiseGrowthFunction_monotone :
  ∀ {X : Type u} [MetricSpace X] (f : X → ℝ) (xBar : X), Monotone (ω[f; xBar]))

/- Proposition 3.34 (3). The growth function bounds the increment at the distance radius. -/
#check (@_root_.sub_le_pointwiseGrowthFunction_dist :
  ∀ {X : Type u} [MetricSpace X] (f : X → ℝ) (xBar x : X),
    ((f x - f xBar : ℝ) : WithTop ℝ) ≤ ω[f; xBar] (dist x xBar))
