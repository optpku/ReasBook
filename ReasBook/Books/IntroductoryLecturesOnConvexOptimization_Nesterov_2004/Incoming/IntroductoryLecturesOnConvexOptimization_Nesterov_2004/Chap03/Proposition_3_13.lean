/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.Subdifferential.PosPart

/- Proposition 3.13 checks the closed-interval description of the subdifferential
of the real positive-part function using
`WithTopConvexAnalysis.subdifferential_posPart_zero`.
Here `posPart_def` identifies the positive part with `max x 0`, and the
subdifferential uses the pointwise lift of this real-valued function. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Proposition_3_13.lean
Proposition 3.13: for `f(x) = (x)_+ = max x 0`, the subdifferential at `0` is exactly the
interval `[0, 1]`. -/
#check (_root_.WithTopConvexAnalysis.subdifferential_posPart_zero :
    WithTopConvexAnalysis.subdifferential (fun x : ℝ ↦ ((x⁺ : ℝ) : WithTop ℝ)) (0 : ℝ) =
      Set.Icc (0 : ℝ) 1)
