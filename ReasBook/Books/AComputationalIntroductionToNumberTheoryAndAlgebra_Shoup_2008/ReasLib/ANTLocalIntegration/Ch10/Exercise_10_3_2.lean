/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
@[expose] public section
namespace ANT.Ch10
open ANTLocal.PrimeGeneration ANTLocal.RandomPrime ANTLocal.Primality
open scoped ENNReal
/-- SourceExercise10.6, including the literal printed piStar/pi bound. Extra2ell
rounds after screening cost O(ell^4), absorbed in O(ell^5); m<9 uses a small table.
This is an amplified design, not the unjustified reversal of a conditional ratio. -/
theorem improved_sophie_prime_generation (hSophie : SophieConjecture) :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)] (rangeOutput m)
        (ENNReal.ofReal (A*(ell^5+(k:ℝ)*ell^3))) C d ∧
      HasOutputLaw P [(m:ℤ),(k:ℤ)] (enhancedSophieMass m k) ∧
      badSophieMass m (enhancedSophieMass m k) ≤ A*(4:ℝ)^(-(k:ℤ))*ell^2 ∧
      badSophieMass m (enhancedSophieMass m k) ≤
        gamma m k * (sophieCount m:ℝ) / Nat.primeCounting m ∧
      gamma m k * (sophieCount m:ℝ) / Nat.primeCounting m ≤ A*gamma m k*ell := by sorry
end ANT.Ch10
