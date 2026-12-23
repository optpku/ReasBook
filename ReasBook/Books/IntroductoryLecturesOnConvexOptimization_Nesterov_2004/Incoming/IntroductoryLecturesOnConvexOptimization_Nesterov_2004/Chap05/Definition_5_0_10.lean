/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Calculus.LineDeriv.Iterated
import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap01.Definition_1_4_16

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Definition_5_0_10.lean
Definition 5.0.10 takes the first three derivatives at zero of the directional slice
`φ(x; t) = f (x + t • u)`. -/
#check (@_root_.directionalSlice :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → E → E → ℝ → ℝ)

#check (@_root_.directionalSlice_apply :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u : E) (t : ℝ), directionalSlice f x u t = f (x + t • u))

/- The first directional derivative is the derivative at zero of the affine slice. -/
#check (@_root_.lineDeriv :
  ∀ (𝕜 : Type*) [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {E : Type*} [AddCommGroup E] [Module 𝕜 E], (E → F) → E → E → F)

/- Eq. (5.u22) identifies the first directional derivative with the derivative of the slice. -/
#check (@_root_.lineDeriv_eq_deriv_directionalSlice :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u : E), lineDeriv ℝ f x u = deriv (directionalSlice f x u) 0)

#check (@_root_.secondDirectionalDerivative :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → E → E → ℝ)

#check (@_root_.thirdDirectionalDerivative :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E], (E → ℝ) → E → E → ℝ)

#check (@_root_.thirdDirectionalDerivative_neg :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : E → ℝ) (x u : E), thirdDirectionalDerivative f x (-u) = -thirdDirectionalDerivative f x u)

#check (@_root_.thirdDirectionalDerivative_eq_iteratedFDeriv :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {x u : E}, ContDiffAt ℝ 3 f x →
      thirdDirectionalDerivative f x u = iteratedFDeriv ℝ 3 f x (fun _ ↦ u))

/- Eq. (5.u24) gives the third Fréchet derivative on `(u, u, u)` at points of an open
domain where the function is `C³`. -/
#check (@_root_.thirdDirectionalDerivative_eq_iteratedFDeriv_of_mem :
  ∀ {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] {dom : Set E} {f : E → ℝ},
    IsOpen dom → ContDiffOn ℝ 3 f dom → ∀ {x u : E}, x ∈ dom →
      thirdDirectionalDerivative f x u = iteratedFDeriv ℝ 3 f x (fun _ ↦ u))

/- Under differentiability, the Fréchet derivative evaluated in a direction gives the line
derivative. Its evaluation is the pairing of the gradient with that direction. -/
#check (@_root_.DifferentiableAt.lineDeriv_eq_fderiv :
  ∀ {𝕜 : Type*} [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
    [NormedSpace 𝕜 F] {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
    {f : E → F} {x v : E}, DifferentiableAt 𝕜 f x → lineDeriv 𝕜 f x v = fderiv 𝕜 f x v)

#check (@_root_.inner_gradient_left :
  ∀ {𝕜 H : Type*} [RCLike 𝕜] [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    [CompleteSpace H] {f : H → 𝕜} {x y : H}, inner 𝕜 (∇ f x) y = fderiv 𝕜 f x y)

#check (@_root_.secondDirectionalDerivative_eq_hessian_quadratic_form :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {f : H → ℝ} {x u : H}, ContDiffAt ℝ 2 f x →
      secondDirectionalDerivative f x u = inner ℝ u (hessian f x u))

/- Eq. (5.u22) gives the gradient pairing `⟪∇ f(x), u⟫` at points of an open domain
where the function is `C³`. -/
#check (@_root_.lineDeriv_eq_inner_gradient_of_mem :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {dom : Set H} {f : H → ℝ}, IsOpen dom → ContDiffOn ℝ 3 f dom → ∀ {x u : H}, x ∈ dom →
      lineDeriv ℝ f x u = inner ℝ (∇ f x) u)

/- Eq. (5.u23) gives the Hessian quadratic form `⟪∇² f(x) u, u⟫` at points of an open
domain where the function is `C³`. The real inner product is symmetric. -/
#check (@_root_.secondDirectionalDerivative_eq_hessian_quadratic_form_of_mem :
  ∀ {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    {dom : Set H} {f : H → ℝ}, IsOpen dom → ContDiffOn ℝ 3 f dom → ∀ {x u : H}, x ∈ dom →
      secondDirectionalDerivative f x u = inner ℝ u (hessian f x u))
