/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_26

open scoped BigOperators

universe uE

variable {E : Type uE} [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

/-
Definition 3.30 checks the chapter's sampled affine-model aggregation formula.

Primary domain:
- convex optimization models obtained by averaging sampled affine minorants.

Sampled owner-style declarations:
- `StdSimplex.IsStrict` in `ReasLib.Analysis.Convex.Combination`, the predicate for
  the textbook's strict-positivity side condition on simplex coefficients
- `sampledAffineMinorant` in `ReasLib.Analysis.Convex.SampledAffineMinorant`, the affine map for
  one sampled oracle model
- the mathlib affine-map sum
  `∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i)) : E →ᵃ[ℝ] ℝ`,
  the canonical owner for the aggregated model
- `sum_smul_sampledAffineMinorant_apply` in `ReasLib.Analysis.Convex.SampledAffineMinorant`, the evaluation
  bridge for that canonical affine-map sum

Best owner abstraction:
- `source-facing`: the textbook aggregated linear model built from sampled points
  `y₀, …, y_N`, weights, and the sampled slopes `g (y k)`
- `core/canonical`: the affine-map sum
  `∑ i, α i • sampledAffineMinorant (y i) (g i) (f (y i))`
- `bridge/view`: the simplex specialization `α = weights.weights` together with the sampled slope
  family `g ∘ y`. `StdSimplex.IsStrict` expresses strict positivity when needed. The affine
  lower-model bounds in `ReasLib.Optimization.Optimality.LowerModel` use the same finite
  averaging construction in Proposition 3.27.

Primitive data:
- `weights : StdSimplex ℝ (Fin (N + 1))`
- `y : Fin (N + 1) → E`
- `f : E → ℝ`
- `g : E → E`

Derived API:
- the owner specialization
  `∑ i, weights.weights i • sampledAffineMinorant (y i) (g (y i)) (f (y i))`
- the pointwise sum formula obtained by unfolding that owner definition

Source/core/bridge triage:
- `source-facing`: the sampled aggregated linear model itself
- `core/canonical`: the affine-map sum above
- `bridge/view`: evaluation of the simplex specialization by
  `sum_smul_sampledAffineMinorant_apply`
-/

section

variable {N : ℕ}

variable (weights : Convexity.StdSimplex ℝ (Fin (N + 1))) (y : Fin (N + 1) → E)
variable (f : E → ℝ) (g : E → E) (x : E)

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Definition_3_30.lean
Definition 3.30 forms the aggregated linear model from sample points `y₀, …, y_N` and normalized
simplex weights. Evaluating this affine-map sum recovers the weighted sum of the sampled affine
oracle models. The textbook assumes strictly positive weights. The defining expression depends
only on the normalized simplex data. -/
#check (_root_.sum_smul_sampledAffineMinorant_apply (fun i ↦ weights.weights i) y (g ∘ y) f x :
  (∑ i, weights.weights i • sampledAffineMinorant (y i) (g (y i)) (f (y i)) : E →ᵃ[ℝ] ℝ) x =
    ∑ i, weights.weights i * (f (y i) + inner ℝ (g (y i)) (x - y i)))

end
