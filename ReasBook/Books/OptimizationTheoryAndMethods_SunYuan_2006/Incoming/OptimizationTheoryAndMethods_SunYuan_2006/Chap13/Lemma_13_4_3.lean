/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_4_3.Direct
import Mathlib.Tactic.Recall

open scoped Matrix.Norms.L2Operator

namespace AdaptivePenaltyNullSpaceMethod

variable {ambientDim constraintDim tangentDim : ℕ}
    {f : EuclideanSpace ℝ (Fin ambientDim) → ℝ}
    {S : Set (EuclideanSpace ℝ (Fin ambientDim))}
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}

-- S-103-L77
recall _root_.AdaptivePenaltyNullSpaceMethod.trialStepNormLowerBound_of_bounded_model
    (h : method.SmoothTrials f S)
    (hm : method.HasSourceQuadraticPenaltyModel f)
    {P T : ℝ} (hP : 1 ≤ P) (hi : ∀ k, 1 ≤ k → ‖method.aPseudoInverse k‖ ≤ P)
    (hT : 0 ≤ T) (hσ : ∀ k, 1 ≤ k → ¬method.terminatedAt k → |method.stageSigma k| ≤ T)
    (ha : 0 < method.ρ₁) (hb : 0 < method.ρ₂)
    (hstop : ∀ i k, 1 ≤ i → i ≤ k → method.terminatedAt i → method.terminatedAt k)
    {δ : ℝ} (hδ : 0 < δ)
    (hr : ∀ k, 1 ≤ k → ¬method.terminatedAt k → δ ≤ method.stoppingResidual k) :
    ∃ β₅ : ℝ, 0 < β₅ ∧ ∀ k, 1 ≤ k → ¬method.terminatedAt k →
      β₅ / method.hessianNormEnvelope k ≤ ‖method.trialStep k‖

#check @exists_trialStepNormLowerBound

end AdaptivePenaltyNullSpaceMethod
