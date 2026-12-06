/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.PrimeGeneration
@[expose] public section
namespace ANT.Ch10
open ANTLocal.PrimeGeneration ANTLocal.RandomPrime ANTLocal.Primality
open scoped ENNReal
/-- The hint requires y≥2, because it explicitly takes out the prime2 factor. -/
theorem rough_sophie_pair_bound (x : ℝ) (y : ℕ) (hx : 0 ≤ x) (hy : 2 ≤ y) :
    (roughPairCount x y:ℝ) ≤ x/2 *
      (∏ p ∈ (Finset.Icc 3 y).filter Nat.Prime, (1-2/(p:ℝ))) +
        (3:ℝ)^(Nat.primeCounting y) := by sorry

/-- SourceExercise10.10: sieve both n and2n+1 before screening, then amplify as
in Exercise10.6. Both cost and all error bounds are kept, conditional on5.24. -/
theorem sieved_sophie_prime_generation (hSophie : SophieConjecture) :
    ∃ P : ANTLocal.RandomIntRAM.Program, ∃ C d : ℕ, ∃ A : ℝ, 0 < A ∧
      ∀ m k : ℕ, 2 ≤ m → 1 ≤ k →
      let ell : ℝ := ANTLocal.IntRAM.bitLength m
      let lenell : ℝ := ANTLocal.IntRAM.bitLength (ANTLocal.IntRAM.bitLength m)
      ANTLocal.RandomIntRAM.ExpectedWithin P [(m:ℤ),(k:ℤ)] (rangeOutput m)
        (ENNReal.ofReal (A*(ell^5/lenell^2+(k:ℝ)*ell^3))) C d ∧
      HasOutputLaw P [(m:ℤ),(k:ℤ)] (sievedSophieMass m k) ∧
      badSophieMass m (sievedSophieMass m k) ≤ A*(4:ℝ)^(-(k:ℤ))*ell^2 ∧
      badSophieMass m (sievedSophieMass m k) ≤
        gamma m k * (sophieCount m:ℝ)/Nat.primeCounting m ∧
      gamma m k * (sophieCount m:ℝ)/Nat.primeCounting m ≤ A*gamma m k*ell := by sorry
end ANT.Ch10
