/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality
open Filter Asymptotics
noncomputable abbrev gamma := ANTLocal.Primality.gamma
/-- Equation (10.5), with a constant uniform in the MR repetition parameter. -/
theorem random_prime_error_and_uniformity (m k : ℕ) (hm : 2 ≤ m) (hk : 1 ≤ k) :
    gamma m k ≤ (4:ℝ)^(-(k:ℤ)) * ((m-1:ℕ):ℝ) / Nat.primeCounting m ∧
    (∀ p q : ℕ, p.Prime → q.Prime → p ≤ m → q ≤ m →
      rpMass m k p = rpMass m k q) ∧
    (∑ p ∈ (Finset.Icc 2 m).filter Nat.Prime, rpMass m k p) > 0 := by sorry

theorem random_prime_error_uniform_bigO :
    ∃ A : ℝ, 0 < A ∧ ∃ m₀ : ℕ, ∀ m ≥ m₀, ∀ k : ℕ, 1 ≤ k →
      gamma m k ≤ A * (4:ℝ)^(-(k:ℤ)) * ANTLocal.IntRAM.bitLength m := by sorry
end ANT.Ch10
