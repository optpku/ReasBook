/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat

/- At a point `x` where `f` is Fréchet differentiable, `fderiv 𝕜 f x` is its derivative
as a continuous linear map. For scalar-valued functions on a complete inner product space,
`DifferentiableAt.hasGradientAt` identifies the canonical gradient at a differentiability
point, and `HasGradientAt.fderiv_apply` evaluates the derivative by pairing that gradient
with the direction. The identity `inner_gradient_left` expresses this pairing directly
using the canonical gradient. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Definition_4_4_7.lean
Definition 4.4.7: for a Fréchet differentiable map `F : E₁ → E₂`, the Jacobian `F′(x)` is the
canonical Fréchet derivative `fderiv`; in the real Euclidean setting of the text, this is the
linear operator `fderiv ℝ F x : E₁ →L[ℝ] E₂` characterized by the usual directional quotient
limit. -/
#check (_root_.fderiv : ∀ (𝕜 : Type*) [NontriviallyNormedField 𝕜]
    {E : Type*} [AddCommGroup E] [Module 𝕜 E] [TopologicalSpace E]
    {F : Type*} [AddCommGroup F] [Module 𝕜 F] [TopologicalSpace F],
    (E → F) → E → (E →L[𝕜] F))

/- For a real-valued differentiable function on a real Hilbert space, applying the Jacobian to a
direction gives the inner product of the gradient with that direction, with the gradient in
the first slot. -/
#check (_root_.inner_gradient_left : ∀ {𝕜 : Type*} {E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
    {f : E → 𝕜} {x y : E}, inner 𝕜 (gradient f x) y = fderiv 𝕜 f x y)
