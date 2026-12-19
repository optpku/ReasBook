/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.MetricSpace.PointwiseGrowth
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_1

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_38.lean
Definition 3.38 gives the pointwise growth profile `ω_f(xBar; t)` of a real-valued function
`f` around a base point `xBar` in `ℝⁿ`. The shared definition works on any metric space.
For `t ≥ 0`, it takes the supremum in `WithTop ℝ` of the increments `f y - f xBar`
over the closed ball of radius `t` centered at `xBar`. The value is `⊤` for unbounded
growth and `0` for negative radii.

`pointwiseGrowthFunction_eq_zero_of_neg` states the negative-radius equation.
Lemma 3.2.1 compares the increment with the growth profile at the signed localization radius.
Proposition 3.34 develops radius monotonicity and radius-evaluation consequences.
-/
#check (@_root_.pointwiseGrowthFunction :
  ∀ {X : Type u} [MetricSpace X], (X → ℝ) → X → ℝ → WithTop ℝ)
