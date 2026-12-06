/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
@[expose] public section
namespace ANT.Ch10
open ANTLocal.PrimeGeneration ANTLocal.RandomPrime
open scoped ENNReal
/-- SourceExercise10.5: two sequential MR tests, with no claim that the density
conjecture is known. Its exact rejection output law is pairWeight-normalized. -/
theorem naive_sophie_prime_generation (hSophie : SophieConjecture) :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)] (rangeOutput m)
        (ENNReal.ofReal (A*(ell^5+(k:ℝ)*ell^4))) C d ∧
      HasOutputLaw P [(m:ℤ),(k:ℤ)] (sophieMass m k) ∧
      badSophieMass m (sophieMass m k) ≤ A*(4:ℝ)^(-(k:ℤ))*ell^2 := by sorry
end ANT.Ch10
