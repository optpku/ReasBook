/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Lemma_3_2_2
import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap03.Proposition_3_34
import ReasLib.Optimization.Algorithms.Subgradient.Localization

open scoped BigOperators PointwiseGrowthFunction SubgradientLocalizationMeasure

universe u

/- Theorem 3.2.2 lies in the chapter's subgradient-localization / best-sampled-gap domain.

Primary mathematical domain:
- real-valued convex analysis on a real inner-product space, organized around the owner
  localization measure `v[g; xStar]`, the owner growth profile `ω[f; xStar]`, and the owner
  finite prefix infimum `bestFunctionValueUpTo`.

Sampled owner-style declarations:
- `subgradientLocalizationMeasure` and
  `sub_le_pointwiseGrowthFunction_of_localizationMeasure` in `Lemma_3_2_1`;
- `bestFunctionValueGapUpTo_le_modulusAtBestRadius` in `Lemma_3_2_2`, the chapter owner theorem
  for passing pointwise bounds to a bound at the best sampled radius;
- `pointwiseGrowthFunction_monotone` in `Proposition_3_34`;
- `bestRadiusUpTo` / `bestFunctionValueUpTo` in `Definition_3_55`.

Best owner abstraction:
- source-facing: the sampled objective-gap estimate of Theorem 3.2.2;
- core/canonical: `pointwiseGrowthFunction` plus
  `bestFunctionValueGapUpTo_le_modulusAtBestRadius`;
- bridge/view: the source-facing sampled minimum `bestFunctionValueUpTo` and sampled localization
  radius `bestRadiusUpTo`.

Primitive data:
- a real-valued function `f`;
- a chosen subgradient selection `g`;
- a sample sequence `xSeq`;
- a minimizer `xStar`, outer radius `R`, Lipschitz constant `M`, and stage `k`.

Derived API:
- the best sampled gap bound.

This item does not use coordinates or finite-dimensional structure, so the ambient space is the
intrinsic real inner-product-space owner rather than the concrete model `EuclideanSpace ℝ (Fin n)`.
The positivity hypothesis on the stepsizes is also redundant here: the theorem only consumes the
already-packaged radius bound `hvk`, so the public API keeps that canonical hypothesis and drops
the unused extra guard.
-/

/- If `f` is `M`-Lipschitz on the closed ball `Metric.closedBall xStar R`, then the pointwise
growth function at every radius `r ∈ [0, R]` is bounded by `(M : ℝ) * r`. -/
#check (_root_.pointwiseGrowthFunction_le_lipschitz_mul :
  ∀ {X : Type u} [MetricSpace X]
    {f : X → ℝ} {xStar : X} {r R : ℝ} {M : NNReal},
    LipschitzOnWith M f (Metric.closedBall xStar R) →
    0 ≤ r → r ≤ R →
    ω[f; xStar] r ≤ (((M : ℝ) * r : ℝ) : WithTop ℝ))

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap03/Theorem_3_2_2.lean
Theorem 3.2.2: if `xStar` is a global minimizer of `f`, `f` is `M`-Lipschitz on the closed
Euclidean ball `B₂(xStar, R)`, `‖x₀ - xStar‖ ≤ R`, and the minimum localization measure
`v_k^* = bestRadiusUpTo (fun i ↦ v_f(xStar; xᵢ)) k` satisfies the standard
projected-subgradient estimate
`v_k^* ≤ (R^2 + ∑_{i=0}^k h_i^2) / (2 ∑_{i=0}^k h_i)`, then the best objective gap up to step `k`
satisfies `f_k^* - f^* ≤ M * (R^2 + ∑_{i=0}^k h_i^2) / (2 ∑_{i=0}^k h_i)`, where
`f_k^* = bestFunctionValueUpTo (fun i ↦ f (xSeq i)) k`.

Proof sketch: apply Lemma 3.2.1 pointwise to the chosen subgradient selection and then take the
best-so-far value over `i = 0, ..., k`, obtaining `f_k^* - f^* ≤ ω_f(xStar; v_k^*)`. Since
`v_k^* ≤ v_0 ≤ ‖x₀ - xStar‖ ≤ R`, the growth function on that radius is bounded by the
Lipschitz estimate `(M : ℝ) * v_k^*`. Substitute the assumed upper bound on `v_k^*`.
-/
#check (_root_.ReasLib.Optimization.Subgradient.best_value_gap_le_lipschitz_mul_stepsize_ratio :
  ∀ {V : Type u} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {f : V → ℝ} {g : V → V}
    (hg : ∀ x : V, IsSubgradientAt (fun y ↦ (f y : WithTop ℝ)) x (g x))
    (xSeq : ℕ → V) {xStar : V} (hxStar : IsMinOn f Set.univ xStar)
    (h : ℕ → ℝ) (k : ℕ) {R : ℝ} {M : NNReal}
    (hLip : LipschitzOnWith M f (Metric.closedBall xStar R))
    (hR : ‖xSeq 0 - xStar‖ ≤ R)
    (hvk :
      bestRadiusUpTo
          (fun i ↦ v[g; xStar] (xSeq i)) k ≤
        (R ^ (2 : ℕ) + ∑ i : Fin (k + 1), (h i) ^ (2 : ℕ)) /
          (2 * ∑ i : Fin (k + 1), h i)),
    bestFunctionValueUpTo (fun i ↦ f (xSeq i)) k - f xStar ≤
      (M : ℝ) *
        ((R ^ (2 : ℕ) + ∑ i : Fin (k + 1), (h i) ^ (2 : ℕ)) /
          (2 * ∑ i : Fin (k + 1), h i)))
