/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Incoming.OptimizationTheoryAndMethods_SunYuan_2006.Compat
import SunYuanOptimizationTheoryMethods.Chapter01.Definition_1_2_3
import ReasLib.Optimization.Algorithms.TrustRegion.NullSpace

-- Domain sampling:
-- * primary domain: Step-3 null-space trust-region predicted-reduction lower bounds in
--   Chapter 13;
-- * inspected project declarations:
--   `nullSpaceReducedGradient`,
--   `nullSpaceStoppingResidual`,
--   `nullSpaceTrialStepCondition`,
--   `TrustRegionSubproblem.predictedReductionLowerBound_of_hasFractionCauchyDecrease`;
-- * best owner abstraction: `nullSpaceTrialStepCondition`;
-- * primitive data: the single-stage null-space trial-step data `c`, `Z`, `g`, `Δ`, `APlus`,
--   `B`, `dHat`, together with `Pred_k`, `ρ₁`, and `ρ₂`;
-- * derived API: the exact `max`-packaged Step-3 lower bound extracted from the owner-level
--   constraint and reduced-gradient bounds, with the scalar `max` lemma itself using only the
--   two lower-bound inequalities it actually consumes.
-- Source/core/bridge triage:
-- * source-facing: `nullSpacePredictedReductionLowerBound`;
-- * core/canonical: `nullSpaceStoppingResidual`, `‖·‖₂`,
--   `nullSpaceTrialStepCondition`;
-- * bridge/view: the scalar Lemma 13.4.2 lower bound built from those owner-level quantities.

open scoped Matrix.Norms.L2Operator

/- OptimizationTheoryAndMethods_SunYuan_2006:Chap13/Lemma_13_4_2.lean
If the predicted reduction dominates the two Step-3 lower bounds, it also dominates their maximum.
The trust-region guard `‖dHat‖ ≤ Δ` belongs to the trial-step condition (13.4.27).
The maximum bound uses the two lower-bound inequalities alone. -/
#check (@_root_.NullSpaceTrustRegionMethod.predictedReduction_ge_max :
  ∀ {ambientDim constraintDim tangentDim : ℕ}
    (predictedReduction ρ₁ ρ₂ : ℝ)
    (c : EuclideanSpace ℝ (Fin constraintDim))
    (Z : Matrix (Fin ambientDim) (Fin tangentDim) ℝ)
    (g : EuclideanSpace ℝ (Fin ambientDim))
    (trustRegionRadius : ℝ)
    (APlus : Matrix (Fin constraintDim) (Fin ambientDim) ℝ)
    (B : Matrix (Fin ambientDim) (Fin ambientDim) ℝ)
    (dHat : EuclideanSpace ℝ (Fin ambientDim))
    (h_constraint :
      (if ‖APlus‖₂ = 0 then
        ρ₁ * ‖c‖
      else
        ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖₂)) ≤
        predictedReduction)
    (h_gradient :
      ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
          min
            (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
            (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖₂)) ≤
        predictedReduction),
    max
        (if ‖APlus‖₂ = 0 then
          ρ₁ * ‖c‖
        else
          ρ₁ * min ‖c‖ (trustRegionRadius / ‖APlus‖₂))
        (ρ₂ * min ‖EqualityConstrained.NullSpace.reducedGradient Z g‖ 1 *
          min
            (Real.sqrt (trustRegionRadius ^ (2 : ℕ) - ‖dHat‖ ^ (2 : ℕ)))
            (‖EqualityConstrained.NullSpace.reducedGradient Z g‖ / (1 + ‖B‖₂))) ≤
      predictedReduction)
