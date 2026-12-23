/-
Authors: Chenyi Li, Wanli Ma, Zichen Wang
Released under Apache 2.0 license as described in the file LICENSE.
Project-level attribution: optpku/ReasBook@f9674e6420188b5921fdbff7917aaf0e10cfa8a0:ReasBook/Books/OptimizationTheoryAndMethods_SunYuan_2006/README.md (Contributors).
-/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import SunYuanOptimizationTheoryMethods.Chapter13.Algorithm_13_4_1
import SunYuanOptimizationTheoryMethods.Chapter13.Lemma_13_4_3

noncomputable section

section

variable {ambientDim constraintDim tangentDim : ℕ}

namespace AdaptivePenaltyNullSpaceMethod

/-- The partial sums in `(13.4.63)`, written from the source denominator
`M_(k+1) = method.hessianNormEnvelope (k + 1)` with the book indices shifted by `k ↦ k + 1`
so the Lean sum starts at `0`. -/
def hessianApproximationReciprocalEnvelopePartialSum
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (N : ℕ) : ℝ :=
  Finset.sum (Finset.Icc 0 N) fun k ↦ 1 / method.hessianNormEnvelope (k + 1)

/-- Unfolding `method.hessianApproximationReciprocalEnvelopePartialSum N` gives the source sum
`∑_{k = 0}^N 1 / M_(k+1)`. -/
theorem hessianApproximationReciprocalEnvelopePartialSum_eq
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (N : ℕ) :
    method.hessianApproximationReciprocalEnvelopePartialSum N =
      Finset.sum (Finset.Icc 0 N) (fun k ↦ 1 / method.hessianNormEnvelope (k + 1)) :=
  rfl

/-- The Step-2 residual `‖c_k‖₂ + ‖Z_kᵀ g_k‖₂` at stage `k`. -/
def stoppingResidual
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (k : ℕ) : ℝ :=
  nullSpaceStoppingResidual
    (method.constraintResidual k)
    (method.nullSpaceBasis k)
    (method.gradient k)

/-- Unfolding `method.stoppingResidual k` gives the Step-2 residual formula at stage `k`. -/
theorem stoppingResidual_eq
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (k : ℕ) :
    method.stoppingResidual k =
      nullSpaceStoppingResidual
        (method.constraintResidual k)
        (method.nullSpaceBasis k)
        (method.gradient k) :=
  rfl

/-- A run has the source-faithful exact Step-2 stopping surface when, at every book index
`k ≥ 1`, termination is equivalent to vanishing Step-2 residual. This keeps the book theorem
free of the owner-level tolerance parameter `ε`. -/
def HasExactStoppingSurface
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) : Prop :=
  ∀ k : ℕ, 1 ≤ k → (method.terminatedAt k ↔ method.stoppingResidual k = 0)

/-- Unfolding `method.HasExactStoppingSurface` gives the exact Step-2 stopping criterion on the
book indices `k ≥ 1`. -/
theorem hasExactStoppingSurface_iff
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) :
    method.HasExactStoppingSurface ↔
      ∀ k : ℕ, 1 ≤ k → (method.terminatedAt k ↔ method.stoppingResidual k = 0) :=
  Iff.rfl

/-- A run has the source-faithful Step-2 semantics required by Theorem 13.4.5 when the stopping
surface is exact on the book indices `k ≥ 1` and any terminated book stage extends to a frozen
zero-residual tail of the totalized `ℕ`-sequence. This rules out the post-termination restart
data that the raw owner leaves unconstrained. -/
def HasSourceFaithfulStoppingRun
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) : Prop :=
  method.HasExactStoppingSurface ∧
    ∀ ⦃k j : ℕ⦄, 1 ≤ k → k ≤ j → method.terminatedAt k →
      method.terminatedAt j ∧
        method.stoppingResidual j = 0 ∧
        method.iterate j = method.iterate k ∧
        method.radius j = method.radius k ∧
        method.incomingSigma j = method.incomingSigma k ∧
        method.stageSigma j = method.stageSigma k

/-- Unfolding `method.HasSourceFaithfulStoppingRun` gives the exact stopping surface together
with the frozen zero-residual post-termination tail used to model the textbook algorithm. -/
theorem hasSourceFaithfulStoppingRun_iff
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim) :
    method.HasSourceFaithfulStoppingRun ↔
      method.HasExactStoppingSurface ∧
        ∀ ⦃k j : ℕ⦄, 1 ≤ k → k ≤ j → method.terminatedAt k →
          method.terminatedAt j ∧
            method.stoppingResidual j = 0 ∧
            method.iterate j = method.iterate k ∧
            method.radius j = method.radius k ∧
            method.incomingSigma j = method.incomingSigma k ∧
            method.stageSigma j = method.stageSigma k :=
  Iff.rfl

/-- A source-faithful stopping run in particular has the exact Step-2 stopping surface. -/
theorem HasSourceFaithfulStoppingRun.hasExactStoppingSurface
    {method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim}
    (h : method.HasSourceFaithfulStoppingRun) :
    method.HasExactStoppingSurface :=
  h.1

/-- If the owner-level stopping tolerance is `0`, then the source-facing Step-2 stopping surface
is exact on every book index `k ≥ 1`. -/
theorem hasExactStoppingSurface_of_epsilon_eq_zero
    (method : AdaptivePenaltyNullSpaceMethod ambientDim constraintDim tangentDim)
    (h_epsilon_eq_zero : method.ε = 0) :
    method.HasExactStoppingSurface := by
  intro k hk
  rw [method.terminatedAt_iff, method.stoppingResidual_eq, h_epsilon_eq_zero]
  constructor
  · intro h_term
    apply le_antisymm h_term
    rw [nullSpaceStoppingResidual_eq]
    positivity
  · intro h_zero
    simp [h_zero]

end AdaptivePenaltyNullSpaceMethod

end
