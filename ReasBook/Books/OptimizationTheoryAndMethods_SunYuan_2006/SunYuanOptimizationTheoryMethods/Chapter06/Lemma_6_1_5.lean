/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter06.Lemma_6_1_4
import ReasLib.Optimization.Algorithms.TrustRegion.ApproximateSolution
import Mathlib.Tactic.Recall

noncomputable section

open scoped Matrix.Norms.L2Operator

variable {n : ℕ}

namespace TrustRegionSubproblem

local notation "Point" => EuclideanSpace ℝ (Fin n)

/-
Chapter 6 already owns the trust-region subproblem data, the quadratic model `q^(k)`,
the feasible set, the Cauchy point, and the operator norm `‖B_k‖₂` through
`Definition_6_1_extra_1`, `Definition_6_1_extra_3`, and `Lemma_6_1_4`. This file keeps only the
source-facing approximate-solution predicates from Lemma 6.1.5 and states the lower bound on
that canonical owner surface.
-/

#check @_root_.TrustRegionSubproblem.hasCauchyModelUpperBound

#check @_root_.TrustRegionSubproblem.hasFractionCauchyDecrease

#check @_root_.TrustRegionSubproblem.isApproximateSolution

#check @_root_.TrustRegionSubproblem.isApproximateSolution_iff

#check @_root_.TrustRegionSubproblem.predictedReduction_cauchyPoint_le_of_hasCauchyModelUpperBound

recall _root_.TrustRegionSubproblem.predictedReductionLowerBound_of_hasFractionCauchyDecrease (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : Point)
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : P.hasFractionCauchyDecrease β₂ step) :
    (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * min P.radius (‖P.gradient‖ / P.hessianOperatorNorm) ≤
      P.predictedReduction step

recall _root_.TrustRegionSubproblem.predictedReductionLowerBound_ofApproximateSolution (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : Point)
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep : P.isApproximateSolution β₂ step) :
    P.predictedReduction step ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)

recall _root_.TrustRegionSubproblem.predictedReduction_pos_of_isApproximateSolution (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : Point)
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hgrad : 0 < ‖P.gradient‖)
    (hstep : P.isApproximateSolution β₂ step) :
    0 < P.predictedReduction step

recall _root_.TrustRegionSubproblem.predictedReductionLowerBound_of_feasible_and_branch (P : TrustRegionSubproblem n) (β₂ : ℝ) (step : Point)
    (hβ₂ : β₂ ∈ Set.Ioc (0 : ℝ) 1)
    (hstep_feasible : step ∈ P.feasibleSet)
    (hstep_branch :
      P.hasCauchyModelUpperBound step ∨ P.hasFractionCauchyDecrease β₂ step) :
    P.predictedReduction step ≥
      if _ : P.hessianOperatorNorm = 0 then
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ * P.radius
      else
        (1 / 2 : ℝ) * β₂ * ‖P.gradient‖ *
          min P.radius (‖P.gradient‖ / P.hessianOperatorNorm)

end TrustRegionSubproblem
