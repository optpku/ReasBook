/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_3_2

/-! Shoup, §10.3.1. The one-round inner rejection sampler is followed by
k − 1 fresh independent rounds. Both candidate laws are normalized. -/

@[expose] public section

namespace Ch10

open ANTLocal.Primality ANTLocal.RandomPrime

/-- The mass of every output is the same for the two-stage sampler and RP with k rounds. -/
theorem rp_outputLaw_eq_twoStage (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    twoStageMass m k = rpMass m k := by
  funext n
  exact ANT.Ch10.two_stage_prime_output_law m k hm hk n

/-- Event form of the equality, summing the masses of possible output values. -/
theorem rp_outputLaw_apply (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) (event : Finset ℕ) :
    (∑ n ∈ event, rpMass m k n) = ∑ n ∈ event, twoStageMass m k n := by
  rw [rp_outputLaw_eq_twoStage m k hm hk]

end Ch10
