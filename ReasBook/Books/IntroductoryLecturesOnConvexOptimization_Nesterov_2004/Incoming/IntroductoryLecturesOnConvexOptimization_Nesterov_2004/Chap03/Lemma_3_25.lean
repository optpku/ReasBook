/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_1

universe u

/-
The typed checks use the comparison theorems in
`ReasLib.Analysis.Convex.Subdifferential.Localization`, which also defines the signed localization
radius `v[g; xBar] x` for the chosen vector field `g`.
`ReasLib.Analysis.MetricSpace.PointwiseGrowth` defines the supremal closed-ball growth profile
`ω[f; xBar] t`, with value zero for negative radii.
`ReasLib.Analysis.Convex.Subdifferential.WithTop` defines `IsSubgradientAt`, applied here to the
real-valued function `f` lifted to `WithTop ℝ`.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_25.lean
If `g x` is a subgradient at `x`, the increment `f x - f xBar` is bounded by the pointwise
growth about `xBar` at the signed localization radius.
-/
#check (@_root_.sub_le_pointwiseGrowthFunction_of_localizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} (xBar x : V),
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      ((f x - f xBar : ℝ) : WithTop ℝ) ≤
        pointwiseGrowthFunction f xBar (subgradientLocalizationMeasure g xBar x))

/- If `g x` is a subgradient at `x`, the signed localization radius is at most `R`, and `f`
is `M`-Lipschitz on the closed ball about `xBar` of radius `R`, the increment is bounded by
`M` times the positive part of the signed localization radius. -/
#check (@_root_.sub_le_lipschitz_mul_max_localizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V} {R : ℝ} {M : NNReal} (xBar x : V),
    IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x) →
      LipschitzOnWith M f (Metric.closedBall xBar R) →
      subgradientLocalizationMeasure g xBar x ≤ R →
      f x - f xBar ≤ (M : ℝ) * max (subgradientLocalizationMeasure g xBar x) 0)
