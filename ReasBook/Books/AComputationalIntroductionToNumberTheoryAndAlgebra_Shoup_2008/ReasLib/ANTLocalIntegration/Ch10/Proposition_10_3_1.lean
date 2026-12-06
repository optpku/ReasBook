/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_2

@[expose] public section

namespace Ch10

open ANTLocal.RandomPrime

/-- First-trial round count conditioned on the candidate being prime. -/
noncomputable def firstPrimeMeanRounds (m k : ℕ) : ℝ := by
  classical
  exact (∑ n ∈ (Finset.Icc 2 m).filter Nat.Prime, expectedRounds n k) /
    (Nat.primeCounting m : ℝ)

theorem firstIterationExpectedRounds_totalExpectation (m k : ℕ) (hm : 2 ≤ m) :
    firstMeanRounds m k =
      firstCompositeMean m k * (1 - (Nat.primeCounting m : ℝ) / ((m - 1 : ℕ) : ℝ)) +
      firstPrimeMeanRounds m k * ((Nat.primeCounting m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  sorry

theorem firstIterationExpectedRounds_le (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    firstMeanRounds m k ≤ 4 / 3 + k * ((Nat.primeCounting m : ℝ) / ((m - 1 : ℕ) : ℝ)) := by
  sorry

end Ch10
