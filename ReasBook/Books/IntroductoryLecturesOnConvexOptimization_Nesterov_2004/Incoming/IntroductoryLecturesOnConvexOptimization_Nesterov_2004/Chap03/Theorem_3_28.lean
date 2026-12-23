/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import ReasLib.Analysis.Convex.CompositeOptimality

open scoped Gradient

universe u

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_28.lean
Theorem 3.28 gives a first-order optimality criterion for convex composite minimization.
For two functions `f` and `Ψ` convex on `Q`, a feasible point `xStar` where `f` is
differentiable minimizes `f + Ψ` on `Q` exactly when
`⟪∇ f xStar, x - xStar⟫ + Ψ x ≥ Ψ xStar` for every `x ∈ Q`.

Sampled owner-style declarations:
- `ConvexOn.isMinOn_iff_variational_inequality_of_hasGradientAt` in `Chap02/Theorem_2_29`
- `ConvexOn.isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential`
  in `ReasLib.Analysis.Convex.CompositeOptimality`
- `ConvexOn.isMinOn_add_iff_variational_inequality_of_hasGradientAt`
  in `ReasLib.Analysis.Convex.CompositeOptimality`
- `ConvexOn.isMinOn_add_iff_gradient_variational_inequality` in `ReasLib.Analysis.Convex.CompositeOptimality`

Best owner abstraction:
- `ConvexOn.isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential`, the primitive
  gradient-witness owner theorem for convex composite minimization on a real inner-product space,
  phrased through the chapter's constrained-subdifferential owner.

Primitive data:
- `ConvexOn ℝ Q f`
- `ConvexOn ℝ Q Ψ`
- `xStar ∈ Q`
- `HasGradientAt f g xStar`

Derived API:
- the raw variational-inequality bridge
  `ConvexOn.isMinOn_add_iff_variational_inequality_of_hasGradientAt`
- the source-facing gradient specialization
  `ConvexOn.isMinOn_add_iff_gradient_variational_inequality`

Source/core/bridge triage:
- source-facing: Theorem 3.28's variational inequality for minimizing `x ↦ f x + Ψ x` on `Q`
- core/canonical: `ConvexOn.isMinOn_add_iff_neg_gradient_mem_constrainedSubdifferential`
- bridge/view: `ConvexOn.isMinOn_add_iff_variational_inequality_of_hasGradientAt` and
  `ConvexOn.isMinOn_add_iff_gradient_variational_inequality`

The criterion holds in complete real inner-product spaces. Convexity of `Q` follows from
convexity of the summands on `Q`, and the gradient-based form requires differentiability of `f`
only at `xStar`. -/
#check (_root_.ConvexOn.isMinOn_add_iff_gradient_variational_inequality :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {Q : Set E} {f Ψ : E → ℝ},
    ConvexOn ℝ Q f → ConvexOn ℝ Q Ψ → ∀ {xStar : E},
      xStar ∈ Q → DifferentiableAt ℝ f xStar →
      (IsMinOn (f + Ψ) Q xStar ↔
        ∀ x ∈ Q, inner ℝ (∇ f xStar) (x - xStar) + Ψ x ≥ Ψ xStar))
