/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Mathlib.Analysis.Calculus.Gradient.Basic

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap04/Text_4_2_1.lean

At a differentiability point `x` of a real-valued function `f`, the gradient is the Riesz
representer of its Fréchet derivative. `DifferentiableAt.hasGradientAt` supplies the canonical
gradient witness. `HasGradientAt.hasFDerivAt` converts a gradient witness into a derivative
witness, and `HasGradientAt.fderiv_apply` evaluates that derivative in any direction using the
supplied gradient vector. `inner_gradient_left` pairs the canonical gradient with a direction
and gives the derivative's value even without a differentiability hypothesis.

These Mathlib results hold on complete inner-product spaces over an `RCLike` scalar field,
including complete real inner-product spaces and the textbook's `EuclideanSpace ℝ (Fin n)`.
-/
#check (_root_.DifferentiableAt.hasGradientAt :
  ∀ {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {f : F → 𝕜} {x : F},
    DifferentiableAt 𝕜 f x → HasGradientAt f (gradient f x) x)

#check (_root_.HasGradientAt.fderiv_apply :
  ∀ {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {f : F → 𝕜} {f' x y : F},
    HasGradientAt f f' x → fderiv 𝕜 f x y = inner 𝕜 f' y)

#check (_root_.inner_gradient_left :
  ∀ {𝕜 F : Type*} [RCLike 𝕜] [NormedAddCommGroup F] [InnerProductSpace 𝕜 F]
    [CompleteSpace F] {f : F → 𝕜} {x y : F},
    inner 𝕜 (gradient f x) y = fderiv 𝕜 f x y)
