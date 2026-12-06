/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Definition_10_3_2_ConditionalExpectation

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime

@[expose] public section

namespace Ch10

open ANTLocal.Primality ANTLocal.RandomPrime

/-- For a composite input to the first trial, the tail at i+1 counts reaching round i+1. -/
noncomputable def compositeRoundTail (m k i : ℕ) : ℝ := by
  classical
  let composites := (Finset.Icc 2 m).filter (fun n ↦ ¬ n.Prime)
  exact (∑ n ∈ composites,
    if i < k ∧ Odd n then oneRoundProbability n ^ i else 0) / composites.card

theorem firstCompositeMean_eq_sum_tail (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    firstCompositeMean m k = ∑ i ∈ Finset.range k, compositeRoundTail m k i := by
  sorry

theorem firstCompositeRoundTail_bound (m k i : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    compositeRoundTail m k i ≤ (1 / 4 : ℝ) ^ i := by
  sorry

theorem firstCompositeMean_le_four_thirds (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    firstCompositeMean m k ≤ 4 / 3 := by
  sorry

end Ch10
