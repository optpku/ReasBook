/-
Authors: Chenyi Li, Siyuan Shao, Yijie Wang, Feiming Wang, Weiran Shi, Yuhao Jiang, Zebo Liu, Wentao Long
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/IntroductoryLecturesOnConvexOptimization_Nesterov_2004/README.md (Contributors).
-/

import Incoming.IntroductoryLecturesOnConvexOptimization_Nesterov_2004.Compat
import ReasLib.Optimization.Duality.SmoothedPrimalDualGap

open ReasLib.Optimization.Duality

universe u v

/- Proposition 6.11 lies in the zero-model smoothing / primal-dual gap complexity domain.

Sampled owner declarations in this domain:
* `balancedSmoothingParameter` in `SmoothedPrimalDualGap`, the shared owner for the chosen
  smoothing scale `μ(N)`;
* `gap_mem_Icc_of_balanced_smoothing` in `SmoothedPrimalDualGap`, the
  shared owner for the explicit-model gap estimate before fixing `ε`;
* `gap_le_of_iteration_bound` in `SmoothedPrimalDualGap`, the stronger
  corollary using the simpler but more restrictive hypothesis `(4 ‖A‖ √(D₁ D₂)) / ε ≤ N`;
* `explicitModelSmoothedProblem_hasFDerivWithinAt_and_gradient_lipschitzOn` in
  `Chap06/Example_6_1_3`, the example-level recall showing that the displayed `L_μ` formula is a
  derived bound rather than a second public owner to be repackaged here.

Best owner abstraction:
* source-facing: the zero-model `ε`-accuracy bridge under the displayed threshold
  `√(N (N + 1)) ≥ 4 ‖A‖ √(D₁ D₂) / ε`;
* core/canonical: `gap_mem_Icc_of_balanced_smoothing`;
* bridge/view: the scalar inequality converting that optimized bound to the final `≤ ε`
  conclusion when `M = 0`.

Primitive data:
* the explicit-model smoothing hypotheses from Theorem 6.3;
* the zero-model specialization `M = 0`;
* the displayed lower bound on `√(N (N + 1))`.

Derived API:
* the final bound `f x_N - φ(\hat u_N) ≤ ε`.

Source/core/bridge triage:
* source-facing: the zero-model complexity consequence stated in Proposition 6.11;
* core/canonical: `gap_mem_Icc_of_balanced_smoothing`;
* bridge/view: the final scalar comparison between
  `4 ‖A‖ √(D₁ D₂) / √(N (N + 1))` and `ε`.

The previous version introduced a tautological wrapper that merely returned its own threshold
hypothesis together with definitional equalities for `μ` and `L_μ`. This refinement deletes that
parallel packaging and states Proposition 6.11 as the actual zero-model specialization of the
shared smoothing-gap owner.
-/

-- Proof sketch: specialize
-- `gap_mem_Icc_of_balanced_smoothing` at `M = 0`, so the upper bound
-- becomes `4 ‖A‖ √(D₁ D₂) / √(N (N + 1))`. Then use the displayed threshold
-- `4 ‖A‖ √(D₁ D₂) / ε ≤ √(N (N + 1))` to bound that quantity by `ε`.

/- IntroductoryLecturesOnConvexOptimization_Nesterov_2004:Chap06/Proposition_6_11.lean
Proposition 6.11: in the case `M = 0`, if the explicit-model smoothing hypotheses from
Theorem 6.3 hold and
`√(N (N + 1)) ≥ 4 ‖A‖ √(D₁ D₂) / ε`, then the primal-dual gap at `(x_N, \hat u_N)` is at most
`ε`. -/
#check (_root_.ReasLib.Optimization.Duality.gap_le_of_zero_model_smoothing :
    ∀ {E₁ : Type u} {E₂ : Type v}
    [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
    (A : E₁ →L[ℝ] StrongDual ℝ E₂) (f fμ : E₁ → ℝ) (φ : E₂ → ℝ)
    (N : ℕ+) (xN : E₁) (u : Fin ((N : ℕ) + 1) → E₂)
    (D₁ D₂ ε : ℝ),
    0 < ε → 0 ≤ D₁ → 0 < D₂ →
    fμ xN ≥ f xN - balancedSmoothingParameter A D₁ D₂ N * D₂ →
    φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ fμ xN →
    fμ xN ≤ f xN →
    fμ xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤
      (4 * ‖A‖ ^ (2 : ℕ) * D₁) /
        (balancedSmoothingParameter A D₁ D₂ N * ((N : ℝ) * ((N : ℝ) + 1))) →
    (4 * ‖A‖ * Real.sqrt (D₁ * D₂)) / ε ≤
      Real.sqrt ((N : ℝ) * ((N : ℝ) + 1)) →
    f xN - φ (Finset.univ.centerMass (linearAverageWeights N) u) ≤ ε)
