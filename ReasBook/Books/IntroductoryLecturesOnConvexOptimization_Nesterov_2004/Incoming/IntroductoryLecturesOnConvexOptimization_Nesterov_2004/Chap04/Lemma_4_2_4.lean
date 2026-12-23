/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Text_4_2_6
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap04.Definition_4_2_7
import ReasLib.Analysis.Calculus.Gradient.PowerDistance.Cubic

universe u

/- Lemma 4.2.4 lies in the Chapter 4 norm-power / Hessian-Lipschitz domain on real Hilbert spaces.

Sampled owner-style declarations:
* `powerDistance` in `Text_4_2_6`
* `hessian` in `Chap01/Definition_1_4_16`
* `HasLipschitzContinuousHessian` in `Definition_4_2_7`
* `HasLipschitzContinuousHessian.norm_sub_le` in `Definition_4_2_7`

Best owner abstraction:
* core/canonical: the global Hessian-Lipschitz owner
  `HasLipschitzContinuousHessian L (powerDistance p x₀)`, written on theorem surfaces as
  `powerDistance p x₀ ∈ C22[L]`

Primitive data:
* the center `x₀ : E`
* the canonical cubic power function `powerDistance (3 : ℝ) x₀`

Derived API:
* the owner membership `powerDistance (3 : ℝ) x₀ ∈ C22[2]`
* the zero-centered specialization `powerDistance (3 : ℝ) (0 : E) ∈ C22[2]`
* the pointwise Hessian estimate obtained from
  `HasLipschitzContinuousHessian.norm_sub_le`

Source/core/bridge triage:
* source-facing: the textbook Hessian estimate for `d₃(x) = (1 / 3) * ‖x‖³`
* core/canonical: the owner assertion
  `powerDistance (3 : ℝ) x₀ ∈ C22[(2 : NNReal)]`
* bridge/view: specialization to `x₀ = 0` and evaluation of the owner inequality at points `x`
  and `y`

The local definition `d3` duplicated the earlier chapter owner `powerDistance`; this file reuses
that owner directly, lifts the Hessian-Lipschitz statement to the intrinsic center parameter `x₀`,
and keeps the textbook zero-centered estimate as a thin specialization.
-/

#check (_root_.powerDistance_three_mem_C22 :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x0 : E),
    powerDistance (3 : ℝ) x0 ∈ C22[(2 : NNReal)])

#check (_root_.powerDistance_three_hessian_norm_sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (x0 x y : E),
    ‖hessian (powerDistance (3 : ℝ) x0) x - hessian (powerDistance (3 : ℝ) x0) y‖ ≤
      (2 : ℝ) * ‖x - y‖)

#check (_root_.powerDistance_three_zero_mem_C22 :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E],
    powerDistance (3 : ℝ) (0 : E) ∈ C22[(2 : NNReal)])

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Lemma_4_2_4.lean
Lemma 4.2.4, pointwise form. For any `x, y ∈ E`, the Hessian of the centered cubic power
function `d₃(x) = (1 / 3) * ‖x‖³` satisfies `‖∇² d₃(x) - ∇² d₃(y)‖ ≤ 2 * ‖x - y‖`.
-/
#check (_root_.powerDistance_three_zero_hessian_norm_sub_le :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (x y : E),
    ‖hessian (powerDistance (3 : ℝ) (0 : E)) x - hessian (powerDistance (3 : ℝ) (0 : E)) y‖ ≤
      (2 : ℝ) * ‖x - y‖)
