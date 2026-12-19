/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_37.lean
In Euclidean cutting-plane analysis, `v_f(xBar; x)` is the signed localization measure for a
chosen subgradient selection `g`, a reference point `xBar`, and an evaluation point `x`. The formula
is defined on any real inner product space with a vector field `g : V → V`. It is zero when
`g x = 0` and equals `inner ℝ (g x) (x - xBar) / ‖g x‖` otherwise.

`ReasLib.Analysis.Convex.Subdifferential.Localization` defines `subgradientLocalizationMeasure`
and supplies the branch lemmas `subgradientLocalizationMeasure_eq_zero_of_eq_zero` and
`subgradientLocalizationMeasure_eq_inner_div_norm_of_ne_zero`, as well as the growth comparison
`sub_le_pointwiseGrowthFunction_of_localizationMeasure`.
-/
#check (@_root_.subgradientLocalizationMeasure :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V], (V → V) → V → V → ℝ)
