/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Analysis.Convex.GradientMonotonicity
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_8

universe u

/- Lemma 4.2.1 lies in the uniformly convex differentiable-analysis domain on real Hilbert
spaces.

Sampled owner-style declarations:
* mathlib `UniformConvexOn`
* `uniformConvexPowerModulus` in `Definition_4_2_8`
* `ConvexOn.of_gradientWithin_monotone`

Best owner abstraction:
* source-facing: the power-type lower bound on the gradient monotonicity pairing
* core/canonical: `UniformConvexOn Q (uniformConvexPowerModulus σp p) d`
* bridge/view: this theorem, which upgrades the source monotonicity inequality to the canonical
  owner predicate

Primitive data:
* the feasible set `Q`
* the objective `d`
* the power parameter `p` in the chapter regime `p ≥ 2`, and the modulus parameter `σp`
* the within-set gradient map `gradientWithin d Q`

Derived API:
* ordinary convexity of `d` on `Q`, obtainable from `ConvexOn.of_gradientWithin_monotone`
* the weighted Jensen inequality obtained by comparing the two segments from the weighted point
* the uniform-convexity owner conclusion

This file therefore keeps only the source-facing monotonicity-to-owner bridge, instead of
introducing any parallel local uniform-convexity wrapper around `UniformConvexOn`. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Lemma_4_2_1.lean
A power lower bound on the within-set gradient pairing gives uniform convexity with the
normalized power modulus. -/
#check (_root_.UniformConvexOn.of_gradientWithin_power_monotone :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {d : E → ℝ} {σp p : ℝ},
    2 ≤ p → Convex ℝ Q → DifferentiableOn ℝ d Q →
    (∀ ⦃x y : E⦄, x ∈ Q → y ∈ Q →
      σp * Real.rpow ‖x - y‖ p ≤ inner ℝ (gradientWithin d Q x - gradientWithin d Q y) (x - y)) →
    UniformConvexOn Q (uniformConvexPowerModulus σp p) d)
