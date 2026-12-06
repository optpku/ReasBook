/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
/-- MR always accepts primes and accepts each composite with probability ≤4^-k. -/
theorem mr_one_sided_error (n k : ℕ) (hn : 1 < n) (hk : 1 ≤ k) :
    (n.Prime → acceptance n k = 1) ∧
    (¬ n.Prime → acceptance n k ≤ (4:ℝ)^(-(k:ℤ))) := by sorry
end ANT.Ch10
