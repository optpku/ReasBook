/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5_2
import ReasLib.Analysis.Convex.Subdifferential.PosPart

/-- On the real line, the inner product is ordinary multiplication. -/
lemma real_inner_eq_mul (g x : ℝ) : inner ℝ g x = g * x :=
  Real.inner_apply g x

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_12.lean
Proposition 3.12: for `f(x) = (x)_+`, the subdifferential at `0` is the interval `[0, 1]`.
The real-lift subgradient criterion reduces membership to the support inequality
`g * x ≤ x⁺` for every real `x`. Testing at `x = -1` and `x = 1` gives the two bounds
on `g`. Conversely, the bounds imply the support inequality on both rays. -/
#check (_root_.WithTopConvexAnalysis.subdifferential_posPart_zero :
    WithTopConvexAnalysis.subdifferential (fun x : ℝ ↦ ((x⁺ : ℝ) : WithTop ℝ)) (0 : ℝ) =
      Set.Icc (0 : ℝ) 1)
