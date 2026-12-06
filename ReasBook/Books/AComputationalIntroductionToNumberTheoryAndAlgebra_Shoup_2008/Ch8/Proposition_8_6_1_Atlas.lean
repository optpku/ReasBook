/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Definition_8_6_1_Setup
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch8.Assumption_8_6_1_Independence
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# The maximum-load statistics of §8.6 (foundation for Proposition 8.6.1)

Data associated with a balls-and-bins experiment `B : BallsAndBins.Setup Ω`: the tail function
`k ↦ P[M ≥ k]` of the maximum load `M = B.maxBin` and the expectation `E[M]`. These are primitive
enough that later statements about `M` import this module directly.
-/

open MeasureTheory

universe u

public section

namespace BallsAndBins

namespace Setup

variable {Ω : Type u} [MeasurableSpace Ω]

/-- The tail function `k ↦ P[M ≥ k]` of the maximum load of the experiment `B`. -/
noncomputable def maxLoadTail (B : BallsAndBins.Setup Ω) (k : ℕ) : ENNReal :=
  B.P {ω | k ≤ B.maxBin ω}

/-- Membership in the tail event: `ω` lies in `{M ≥ k}` exactly when `k ≤ B.maxBin ω`. -/
theorem maxLoadTail_mem (B : BallsAndBins.Setup Ω) (k : ℕ) (ω : Ω) :
    ω ∈ {ω' | k ≤ B.maxBin ω'} ↔ k ≤ B.maxBin ω :=
  Iff.rfl

/-- The tail of the probability law of `M` is at most one: `P[M ≥ k] ≤ 1`. -/
theorem maxLoadTail_le_one (B : BallsAndBins.Setup Ω) (k : ℕ) : B.maxLoadTail k ≤ 1 :=
  B.isProbabilityMeasure.measure_univ ▸ measure_mono (Set.subset_univ _)

/-- The expected maximum load `E[M] = ∫ ω, (M ω : ℝ) ∂P` of the experiment `B`. -/
noncomputable def expectedMaxLoad (B : BallsAndBins.Setup Ω) : ℝ :=
  ∫ ω, (B.maxBin ω : ℝ) ∂B.P

/-- Specification of the expected maximum load: it is the integral of the `ℝ`-valued maximum
load against the experiment's probability measure. -/
theorem expectedMaxLoad_spec (B : BallsAndBins.Setup Ω) :
    B.expectedMaxLoad = ∫ ω, (B.maxBin ω : ℝ) ∂B.P := sorry

/-- The expected maximum load is nonnegative. -/
theorem expectedMaxLoad_nonneg (B : BallsAndBins.Setup Ω) : 0 ≤ B.expectedMaxLoad :=
  integral_nonneg fun ω ↦ Nat.cast_nonneg (B.maxBin ω)

end Setup

end BallsAndBins

end
