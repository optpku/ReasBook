/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.InnerProductSpace.NormPow
import ReasLib.Analysis.Calculus.Gradient.PowerDistance

open scoped Gradient

noncomputable section

universe u

/-
IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean
Text 4.2.6 lies in real inner-product-space norm-power calculus.
-/

/- Text 4.2.6 lies in real inner-product-space norm-power calculus.

Layer targeted by this refinement:
- source-facing: the centered power-distance `x ↦ (1 / p) * ‖x - x₀‖^p`;
- core/canonical: mathlib's `hasFDerivAt_norm_rpow` and the chapter/mathlib owner
  `HasGradientAt`;
- bridge/view: the differentiability consequences below.

Sampled owner-style declarations:
- `HasGradientAt` in `Mathlib.Analysis.Calculus.Gradient.Basic`;
- `HasGradientAt.differentiableAt`;
- `hasFDerivAt_norm_rpow` in `Mathlib.Analysis.InnerProductSpace.NormPow`;
- `HasFDerivAt.hasGradientAt`.

Primitive data:
- the exponent `p : ℝ`;
- the center `x₀ : E`.

Derived API:
- the pointwise expansion of `powerDistance`;
- the gradient formula;
- differentiability at a point and on the whole space.

There is no earlier chapter owner for this centered Euclidean power function itself, so the
source-facing owner `powerDistance` stays public. The gradient theorem is refined to reuse the
canonical norm-power derivative owner instead of a parallel local wheel. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.powerDistance : ∀ {E : Type u} [NormedAddCommGroup E], ℝ → E → E → ℝ)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.powerDistance_apply : ∀ {E : Type u} [NormedAddCommGroup E] (p : ℝ) (x0 x : E),
  _root_.powerDistance p x0 x = (1 / p) * ‖x - x0‖ ^ p)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.hasGradientAt_powerDistance_of_one_lt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : ℝ}, 1 < p → (x0 x : E) →
    HasGradientAt (_root_.powerDistance p x0)
      (‖x - x0‖ ^ (p - 2) • (x - x0)) x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.hasGradientAt_powerDistance :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : ℝ}, 2 ≤ p → (x0 x : E) →
    HasGradientAt (_root_.powerDistance p x0)
      (‖x - x0‖ ^ (p - 2) • (x - x0)) x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.differentiableAt_powerDistance :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : ℝ}, 2 ≤ p → (x0 x : E) →
    DifferentiableAt ℝ (_root_.powerDistance p x0) x)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_6.lean -/
#check (_root_.differentiable_powerDistance :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {p : ℝ}, 2 ≤ p → (x0 : E) →
    Differentiable ℝ (_root_.powerDistance p x0))
