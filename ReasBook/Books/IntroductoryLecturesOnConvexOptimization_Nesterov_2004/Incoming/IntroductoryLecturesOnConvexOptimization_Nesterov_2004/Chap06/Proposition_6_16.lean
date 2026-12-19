/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Chap06.Definition_6_14
import ReasLib.Analysis.Convex.Entropy

open scoped BigOperators
open scoped StandardSimplex

noncomputable section

/- Proposition 6.16 lies in the finite simplex / entropy-smoothing domain.

Sampled owner declarations:
* `normalizedEntropyProxFunction` and `normalizedEntropyProxFunction_apply` in
  `Chap06/Definition_6_14`;
* `entropyRegularizedSimplexObjective` and `entropyRegularizedSimplexObjective_apply` in
  `Chap06/Lemma_6_4`;
* `smoothedPrimalObjective` in `Chap06/Definition_6_30`.

Best owner abstraction:
* source-facing: the entropy-smoothed simplex supremum attached to the affine scores
  `j ↦ ⟪a_j, x⟫ + b_j`;
* core/canonical: `normalizedEntropyProxFunction`, with the later chapter owners
  `entropyRegularizedSimplexObjective` and `smoothedPrimalObjective` for the same smoothing
  pattern;
* bridge/view: Proposition 6.16's explicit expansion of the normalized entropy prox term.

Primitive data:
* a real inner-product space `E`;
* the finite affine family `a`, `b`, the linear term `c`, the simplex size `m`, and the
  smoothing parameter `μ`.

Derived API:
* the explicit source-facing entropy expansion of the smoothed simplex supremum.

The previous version introduced a local wrapper `entropySmoothedAffineObjective` whose only role
was to restate the displayed supremum formula. The proposition is expressed directly in the
canonical simplex/entropy language.
-/

universe u

-- Proof sketch: compare the two `Set.range` supremum sets pointwise, then expand
-- `normalizedEntropyProxFunction m u = Real.log (m : ℝ) + ∑ j, u j * Real.log (u j)` inside the
-- supremum.
/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_16.lean
Proposition 6.16 expresses how the entropy-smoothed approximation of
`x ↦ ⟪c, x⟫ + max_j (⟪a_j, x⟫ + b_j)` is obtained by replacing the entropy prox-function on
`Δ_m` with its explicit formula `log m + ∑_j u_j log u_j`. -/
#check (_root_.sSup_normalizedEntropyAffine_eq_expansion :
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (m : ℕ+) (c x : E) (a : Fin (m : ℕ) → E) (b : Fin (m : ℕ) → ℝ) (μ : ℝ),
    inner ℝ c x +
      sSup
        (Set.range fun u : Δ[m] ↦
          (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
            μ * normalizedEntropyProxFunction m u) =
      inner ℝ c x +
        sSup
          (Set.range fun u : Δ[m] ↦
            (∑ j : Fin (m : ℕ), u j * (inner ℝ (a j) x + b j)) -
              μ * ∑ j : Fin (m : ℕ), u j * Real.log (u j) -
                μ * Real.log (m : ℝ)))
