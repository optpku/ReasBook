/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap05.Definition_5_1_1
import ReasLib.Analysis.Calculus.LineDeriv.Iterated
import ReasLib.Analysis.Calculus.Gradient.DirectionalSlice
import ReasLib.Analysis.Convex.SelfConcordance

universe u v

/- Lemma 5.1.1 is the affine-precomposition bridge for the Chapter 5 self-concordance data.

Primary domain:
- affine pullbacks in the Chapter 5 self-concordance / differential-calculus layer

Sampled owner-style declarations in this domain:
- `hessian`
- `hessianLocalNorm`
- `secondDirectionalDerivative_eq_hessian_quadratic_form`
- `thirdDirectionalDerivative`
- `ContinuousAffineMap`
- `IsSelfConcordantOnWith`

Source/core/bridge triage:
- source-facing: the Chapter 5.1 affine change-of-variables formulas
- core/canonical: the continuous affine pullback `g : E →ᴬ[ℝ] E₁` together with `hessian`,
  `thirdDirectionalDerivative`, and the Chapter 5 local-norm owner from `Definition_5_1_1`
- bridge/view: the textbook presentation `x ↦ A x + b`, recovered from
  `A.toContinuousAffineMap + ContinuousAffineMap.const ℝ E b`

Primitive data:
- the objective `f`
- the continuous affine map `g`
- the Hessian operator and third Fréchet derivative

Derived API:
- the linear part `g.contLinear`
- `‖u‖[f; x]`
- the self-concordance transfer theorem proved downstream in `Theorem_5_1_2`

This file therefore records only the affine-precomposition identities for the Chapter 5 owner
data, reusing the existing upstream owners instead of introducing another parallel wrapper API.
The previous `(A, b)` surface was too low-level for the Fréchet-calculus owners `hessian` and
`hessianLocalNorm`, because those identities are naturally statements about continuous affine
pullbacks. The textbook `A x + b` presentation is a thin view of this owner abstraction rather
than the primitive public data. -/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap05/Lemma_5_1_1.lean
Lemma 5.1.1. Continuous affine precomposition transports the base point to `g x`
and the direction to `g.contLinear u`. -/
#check (_root_.hessianQuadraticForm_comp_affine :
  ∀ {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) (_hf : ContDiffAt ℝ 2 f (g x)),
    inner ℝ u (hessian (f ∘ g) x u) =
      inner ℝ (g.contLinear u) (hessian f (g x) (g.contLinear u)))

#check (_root_.hessianLocalNorm_comp_affine :
  ∀ {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E) (_hf : ContDiffAt ℝ 2 f (g x)),
    ConvexAnalysis.hessianLocalNorm (f ∘ g) x u =
      ConvexAnalysis.hessianLocalNorm f (g x) (g.contLinear u))

#check (_root_.thirdDirectionalDerivative_comp_affine :
  ∀ {E : Type u} {E₁ : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    (f : E₁ → ℝ) (g : E →ᴬ[ℝ] E₁) (x u : E),
    thirdDirectionalDerivative (f ∘ g) x u =
      thirdDirectionalDerivative f (g x) (g.contLinear u))
