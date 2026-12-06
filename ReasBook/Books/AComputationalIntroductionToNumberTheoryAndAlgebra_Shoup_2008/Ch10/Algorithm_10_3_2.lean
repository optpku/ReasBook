/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomPrime
@[expose] public section
namespace ANT.Ch10
open ANTLocal.Primality ANTLocal.RandomPrime
noncomputable abbrev twoStagePrimeProcedure := twoStageFuel
/-- Inner RP(m,1), followed by k-1 independent rounds, has exactly RP(m,k)'s law. -/
theorem two_stage_prime_output_law (m k : ℕ) (hm : 2 ≤ m) (hk : 2 ≤ k) :
    ∀ n, twoStageMass m k n = rpMass m k n := by sorry

theorem two_stage_prime_implementation :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∀ m k : ℕ,
      2 ≤ m → 2 ≤ k →
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)] (rangeOutput m) ⊤ C d ∧
      HasOutputLaw P [(m:ℤ),(k:ℤ)] (twoStageMass m k) := by sorry
end ANT.Ch10
