/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Definition_3_1_5
import ReasLib.Analysis.Convex.Subdifferential.WithTopGradient

open scoped Gradient WithTopConvexAnalysis

universe u

export WithTopConvexAnalysis (gradient_mem_subdifferential_of_hasGradientAt)

/-
Lemma 3.1.7 lies in the chapter's extended-valued convex-analysis / subdifferential-calculus
domain on real inner-product spaces.

Sampled owner-style declarations:
- `withTopEffectiveDomain` in `Definition_3_3`, the chapter owner for the finite-value domain;
- `withTopRealPart` in `Definition_3_3`, the canonical real-valued representative on that domain;
- `ConvexOn ℝ (dom f) (withTopRealPart f)` in `Definition_3_3`, the owner convexity surface;
- `subdifferential` in `Definition_3_1_5`, the owner set-valued subgradient API.

Best owner abstraction:
- source-facing: the singleton-subdifferential theorem below;
- core/canonical: `withTopEffectiveDomain`, `withTopRealPart`,
  `ConvexOn ℝ (dom f) (withTopRealPart f)`, and
  `subdifferential`;
- bridge/view: none beyond the theorem statement itself.

Primitive data:
- the ambient `WithTop ℝ`-valued function `f`;
- the base point `x`;
- convexity on the canonical owner surface;
- interior-point membership in the effective domain;
- the primitive gradient witness `HasGradientAt (withTopRealPart f) g x`.

Derived API:
- `subdifferential_eq_singleton_of_hasGradientAt`;
- `subdifferential_eq_singleton_gradient`.

The previous version duplicated the effective-domain, finite-real-part, convexity, and
subdifferential definitions locally. Those notions already have chapter owners upstream, so this
file states the source-facing theorem directly on that owner API instead of maintaining a
parallel wrapper layer. The textbook writes the result on `ℝⁿ`, but the owner declarations used
here only need a complete real inner-product space, and the scalar cannot be weakened away from
`ℝ` because both `gradient` and the chapter subgradient API are formulated through the real inner
product pairing.
-/

#check (@_root_.gradient_support_inequality_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x),
    ∀ ⦃y : E⦄, y ∈ dom f →
      withTopRealPart f y ≥ withTopRealPart f x + inner ℝ g (y - x))

#check (@_root_.WithTopConvexAnalysis.gradient_mem_subdifferential_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x),
    g ∈ ∂ f(x))

#check (@_root_.WithTopConvexAnalysis.eq_gradient_of_mem_subdifferential_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} {x g h : E}
    (hx : x ∈ interior (dom f))
    (hgrad : HasGradientAt (withTopRealPart f) g x)
    (hh : h ∈ ∂ f(x)),
    h = g)

#check (@_root_.subdifferential_eq_singleton_of_hasGradientAt :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f)) {g : E}
    (hgrad : HasGradientAt (withTopRealPart f) g x),
    ∂ f(x) = {g})

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Lemma_3_1_7.lean
Lemma 3.1.7 identifies the subdifferential at an interior point of the effective domain
with the singleton containing the gradient of the differentiable finite real part. -/
#check (@_root_.subdifferential_eq_singleton_gradient :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → WithTop ℝ} (hf : ConvexOn ℝ (dom f) (withTopRealPart f)) {x : E}
    (hx : x ∈ interior (dom f))
    (hfd : DifferentiableAt ℝ (withTopRealPart f) x),
    ∂ f(x) = {∇ (withTopRealPart f) x})
