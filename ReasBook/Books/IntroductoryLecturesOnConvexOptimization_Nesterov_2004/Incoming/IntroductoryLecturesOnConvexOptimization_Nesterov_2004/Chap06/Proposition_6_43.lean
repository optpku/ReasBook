/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Optimality.ObjectiveGap

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_43.lean
Proposition 6.43: if `xStar` minimizes the composite objective `\bar f = f + Ψ` on `Q` and
`δ` dominates the gap `\bar f(x) - \bar f(xStar)` for every `x`, then for each `x` the same gap
is nonnegative and still bounded above by `δ x`.
-/
#check (_root_.ReasLib.Optimization.Optimality.composite_gap_le_and_nonneg :
    ∀ {Q : Type u} {f Ψ δ : Q → ℝ} {xStar x : Q}
    (hxStar : IsMinOn (f + Ψ) Set.univ xStar)
    (hdelta :
      ∀ y : Q, δ y ≥ (f y + Ψ y) - (f xStar + Ψ xStar)),
    δ x ≥ (f x + Ψ x) - (f xStar + Ψ xStar) ∧
      0 ≤ (f x + Ψ x) - (f xStar + Ψ xStar))
