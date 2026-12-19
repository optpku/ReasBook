/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Example_5_1_2
import ReasLib.Analysis.Convex.SelfConcordance.PowerBarrier

open Filter

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Example_5_1_5.lean
Example 5.1.5. For `p > 0`, the regularized power barrier
`f_p(x) = (1 / 2) x^2 + 1 / (p x^p) - 1 / p` is self-concordant on `(0, ∞)`
with constant `1 + p / 2`. The chapter predicate and the shared predicate
agree by `IsSelfConcordantOnWith.iff_canonical`.
-/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier_isSelfConcordantOnWith :
    ∀ {p : ℝ} (hp : 0 < p),
    ConvexAnalysis.IsSelfConcordantOnWith (Set.Ioi (0 : ℝ)) (Real.toNNReal (1 + p / 2))
      (ConvexAnalysis.regularizedPowerBarrier p))

/- The univariate family is the quadratic objective plus a normalized reciprocal power. -/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier :
    ℝ → ℝ → ℝ)

/- The evaluation formula holds for every real parameter and point. -/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier_apply :
    ∀ (p x : ℝ),
    ConvexAnalysis.regularizedPowerBarrier p x =
      (1 / 2 : ℝ) * x ^ (2 : ℕ) + 1 / (p * Real.rpow x p) - 1 / p)

/- For positive parameters and points, the Hessian quadratic form is the squared
direction times the scalar second derivative. -/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier_hessian_quadratic_form_eq :
    ∀ {p x u : ℝ} (hp : 0 < p) (hx : x ∈ Set.Ioi (0 : ℝ)),
    inner ℝ u (hessian (ConvexAnalysis.regularizedPowerBarrier p) x u) =
      u ^ (2 : ℕ) * (1 + (p + 1) / x ^ (p + 2)))

/- At the same positive parameters and points, the local norm scales the absolute
direction by the square root of the scalar second derivative. -/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier_hessianLocalNorm_eq :
    ∀ {p x u : ℝ} (hp : 0 < p) (hx : x ∈ Set.Ioi (0 : ℝ)),
    ConvexAnalysis.hessianLocalNorm (ConvexAnalysis.regularizedPowerBarrier p) x u =
      |u| * Real.sqrt (1 + (p + 1) / x ^ (p + 2)))

/- For positive parameters and points, the third directional derivative is the
cube of the direction times the signed third derivative of the reciprocal power. -/
#check (_root_.ConvexAnalysis.regularizedPowerBarrier_thirdDirectionalDerivative_eq :
    ∀ {p x u : ℝ} (hp : 0 < p) (hx : x ∈ Set.Ioi (0 : ℝ)),
    thirdDirectionalDerivative (ConvexAnalysis.regularizedPowerBarrier p) x u =
      -((p + 1) * (p + 2)) * u ^ (3 : ℕ) / x ^ (p + 3))

/- As `p → 0⁺`, the regularized power barrier converges at every positive `x` to
`(1 / 2) x^2 - log x`. -/
#check (_root_.ConvexAnalysis.tendsto_regularizedPowerBarrier_at_zero :
    ∀ {x : ℝ} (hx : 0 < x),
    Tendsto (fun p : ℝ ↦ ConvexAnalysis.regularizedPowerBarrier p x)
      (nhdsWithin (0 : ℝ) (Set.Ioi (0 : ℝ)))
      (nhds ((1 / 2 : ℝ) * x ^ (2 : ℕ) - Real.log x)))
