/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.QuasiNewton.IterationBounds

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Proposition_7_39.lean
Proposition 7.39. Let `f^* > 0` and `δ ∈ (0, 1 / 2)`. Suppose the quasi-Newton best point
`x_k^*` satisfies
`(1 - δ) (f(x_k^*) - f^*) f^* ≤ δ \hat f(x^*) + L² R² / (2 n (e^{δ (k + 1) / n} - 1))`
with `\hat f(x^*) = (1 / 2) (f^*)²`. If the iteration index `k` is at least
`R_n(δ) = (n / δ) log (1 + L² R² / (n δ (1 - 2δ) (f^*)²))` in positive natural
dimension `n`, then
`f(x_k^*) ≤ (1 + δ) f^*`.

The equation `QuasiNewton.relativeScaleIterationBound_def` gives the logarithmic formula.
It yields a lower bound on `exp (δ (k + 1) / n) - 1` and hence bounds the exponential
remainder by `δ (1 - 2δ) (f^*)² / 2`. Adding the term
`δ (f^*)² / 2` gives `δ (1 - δ) (f^*)²`. Dividing by the positive factor `(1 - δ) f^*`
gives the upper gap bound `f(x_k^*) - f^* ≤ δ f^*`.

Two-sided relative accuracy, expressed by `IsRelativeAccuracy`, also requires
`f^* ≤ f(x_k^*)`.
-/
#check (_root_.QuasiNewton.upper_relative_accuracy_of_iteration_bound :
  ∀ {X : Type u} (f : X → ℝ) (xkStar : X) (n : ℕ+) (δ L R fStar : ℝ) (k : ℕ)
    (hδ : δ ∈ Set.Ioo (0 : ℝ) (1 / 2))
    (hfStar : 0 < fStar)
    (hEstimate :
      (1 - δ) * (f xkStar - fStar) * fStar ≤
        δ * ((1 / 2 : ℝ) * fStar ^ (2 : ℕ)) +
          (L ^ (2 : ℕ) * R ^ (2 : ℕ)) /
            (2 * (n : ℝ) * (Real.exp (δ * ((k + 1 : ℕ) : ℝ) / (n : ℝ)) - 1)))
    (hk : QuasiNewton.relativeScaleIterationBound n δ L R fStar ≤ (k : ℝ)),
    f xkStar ≤ (1 + δ) * fStar)
