/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_30
import ReasLib.Analysis.Convex.RegularizedMax.Gradient
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Proposition_2_3
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap02.Theorem_2_30

open scoped Gradient

universe u v

/- This item lies in the Chapter 6 smoothed-primal / Danskin-gradient domain.

Sampled owner-style declarations:
- `smoothedPrimalObjective`, `smoothedPrimalObjectiveMaximand`, and
  `smoothedPrimalObjectiveArgmax` in `Chap06/Definition_6_30`, the chapter owners for the
  regularized primal smoothing formula and the canonical argmax set of the textbook maximizer
  `u_{μ₂}(x)`;
- `ReasLib.Convex.eq_of_isMaxOn_regularizedLinear` in `ReasLib.Analysis.Convex.RegularizedMaximizer`,
  the uniqueness theorem for the penalized dual maximizer under convexity of `\hat φ` and strong convexity of `d₂`;
- `nesterovSmoothedObjective_hasFDerivAt` and `smoothedObjective_gradient_lipschitz` in
  `Chap06/Theorem_6_1`, the zero-`\hat f` whole-space smoothing surfaces;
- `explicitModelSmoothedProblem_hasFDerivWithinAt_and_gradient_lipschitzOn` in
  `Chap06/Proposition_6_10`, the additive within-set gradient/Lipschitz owner for an explicit
  model `\hat f + f_μ`.

Best owner abstraction:
- source-facing: the uniqueness, gradient formula, and Lipschitz estimate for the smoothed primal
  objective `f_{μ₂}`;
- core/canonical: `smoothedPrimalObjective`, `smoothedPrimalObjectiveArgmax`,
  `HasGradientWithinAt` and `LipschitzOnWith`;
- bridge/view: a chosen argmax selector `uμ₂` and the Riesz-vector form
  `(InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x))` of the textbook term `A^* u_{μ₂}(x)`.

Primitive data:
- the primal and dual feasible sets `Q₁`, `Q₂`;
- the smooth primal term `hatf`, the convex dual term `hatφ`, the prox term `d₂`, and the
  smoothing parameter `μ₂`;
- a chosen gradient field `gradHatf` for `hatf` on `Q₁`;
- a chosen selection `uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x`;
- pointwise within-gradient hypotheses for `hatf` on `Q₁`, convexity of `hatφ` on `Q₂`, and
  `1`-strong convexity of `d₂` on `Q₂`.

Derived API:
- uniqueness of the feasible maximizer defining `u_{μ₂}(x)`;
- the within-set gradient formula for `smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂` on the
  displayed gradient field on `Q₁`;
- the corresponding Lipschitz bound on that displayed gradient field.

Semantic recall:
- LeanSearch hit: `HasGradientWithinAt`, `gradientWithin`.
- `gradientWithin` and `HasGradientWithinAt.fderivWithin_apply` confirmed the
  `UniqueDiffWithinAt` side condition for identifying a canonical within-gradient value, so the
  source-facing statements below use an explicit gradient field `gradHatf` for `\hat f` and state
  the displayed gradient field for `f_{μ₂}` directly over `Q₁`.

The checks below refer to the shared regularized maximum API for the chosen selector.
-/

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_24.lean
Proposition 6.24 (1) [Chapter6_2.json:64]: if `\hat f` has within-gradient field
`gradHatf` on `Q₁`,
`\hat φ` is convex on `Q₂`, `d₂` is `1`-strongly convex on `Q₂`, and `u_{μ₂}` selects a feasible
maximizer of the penalized dual maximand, then that maximizer is unique for every
`x ∈ Q₁`, and the smoothed primal objective has within-gradient
`gradHatf x + A^* u_{μ₂}(x)` on `Q₁`.
-/
#check (_root_.smoothedPrimalObjective_argmax_unique_and_hasGradientWithinAt :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {gradHatf : E₁ → E₁} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ}
    (hμ₂ : 0 < μ₂)
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hhatf_grad : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt hatf (gradHatf x) Q₁ x)
    {uμ₂ : E₁ → E₂}
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x),
    (∀ ⦃x : E₁⦄, x ∈ Q₁ → ∀ ⦃u : E₂⦄,
      u ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x → u = uμ₂ x) ∧
    (∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt
        (smoothedPrimalObjective A Q₂ hatf hatφ d₂ μ₂)
        (gradHatf x +
          (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x)))
        Q₁ x))

/- Proposition 6.24 (2) [Chapter6_2.json:64]: if, in addition,
`gradHatf` is Lipschitz on `Q₁` with constant `L₁(\hat f)`, then the displayed gradient field of
`f_{μ₂}` is Lipschitz on `Q₁` with constant
`L₁(\hat f) + μ₂⁻¹ ‖A‖²`.
-/
#check (_root_.smoothedPrimalObjective_gradientWithin_lipschitzOn :
  ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [InnerProductSpace ℝ E₁] [CompleteSpace E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂)
    {Q₁ : Set E₁} {Q₂ : Set E₂}
    {hatf : E₁ → ℝ} {gradHatf : E₁ → E₁} {hatφ d₂ : E₂ → ℝ} {μ₂ : ℝ} {Lhatf : NNReal}
    (hμ₂ : 0 < μ₂)
    (hhatφ : ConvexOn ℝ Q₂ hatφ)
    (hd₂ : StrongConvexOn Q₂ 1 d₂)
    (hhatf_grad : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      HasGradientWithinAt hatf (gradHatf x) Q₁ x)
    {uμ₂ : E₁ → E₂}
    (huμ₂ : ∀ ⦃x : E₁⦄, x ∈ Q₁ →
      uμ₂ x ∈ smoothedPrimalObjectiveArgmax A Q₂ hatφ d₂ μ₂ x)
    (hhatf_lipschitz : LipschitzOnWith Lhatf gradHatf Q₁),
    LipschitzOnWith
      (Lhatf + Real.toNNReal ((1 / μ₂) * ‖A‖ ^ (2 : ℕ)))
      (fun x ↦ gradHatf x +
        (InnerProductSpace.toDual ℝ E₁).symm (A.flip (uμ₂ x))) Q₁)
