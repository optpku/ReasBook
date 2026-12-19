/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap07.Definition_7_1
import ReasLib.Optimization.Optimality.RelativeScaleAccuracy

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap07/Definition_7_65.lean
Definition 7.65 compares a real maximization value `phiBar` with a positive optimal value
`phiStar`. For `δ > 0`, the bounds are `phiStar * Real.exp (-δ) ≤ phiBar ≤ phiStar`,
which also force `phiBar > 0`. On taking reciprocals, the bounds give the multiplicative
relative accuracy of Definition 7.1 at tolerance `Real.exp δ - 1`. The scale bounds concern
scalar values, while the additive approximation of Definition 3.34 uses an objective gap
and Definition 7.92 concerns relative approximation on a feasible set.
-/
#check (_root_.IsRelativeScaleDeltaApproximation : (phiStar δ phiBar : ℝ) → Prop)

#check (_root_.IsRelativeScaleDeltaApproximation.optimal_pos :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar → 0 < phiStar)

#check (_root_.IsRelativeScaleDeltaApproximation.delta_pos :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar → 0 < δ)

#check (_root_.IsRelativeScaleDeltaApproximation.approx_le :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar → phiBar ≤ phiStar)

#check (_root_.IsRelativeScaleDeltaApproximation.optimal_mul_exp_neg_le :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar →
    phiStar * Real.exp (-δ) ≤ phiBar)

#check (_root_.IsRelativeScaleDeltaApproximation.approx_pos :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar → 0 < phiBar)

#check (_root_.IsRelativeScaleDeltaApproximation.toIsRelativeAccuracy_inv :
  ∀ {phiStar δ phiBar : ℝ}, IsRelativeScaleDeltaApproximation phiStar δ phiBar →
    IsRelativeAccuracy (1 / phiStar) (Real.exp δ - 1) (1 / phiBar))

#check (_root_.isRelativeScaleDeltaApproximation_iff :
  ∀ (phiStar δ phiBar : ℝ), IsRelativeScaleDeltaApproximation phiStar δ phiBar ↔
    0 < phiStar ∧ 0 < δ ∧ phiStar ≥ phiBar ∧ phiBar ≥ phiStar * Real.exp (-δ))
