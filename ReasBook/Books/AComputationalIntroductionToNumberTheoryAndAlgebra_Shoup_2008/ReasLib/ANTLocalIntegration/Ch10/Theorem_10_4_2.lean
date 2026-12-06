/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Algorithm_10_4_3
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_4_2_ExponentMultiple
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch10.Theorem_10_1_2_Carmichael

@[expose] public section
namespace Ch10
open ANTLocal.ExponentFactoring ANTLocal.RandomIntRAM ANTLocal.IntRAM
open scoped ENNReal

/-- The input includes a nonzero signed multiple of the group exponent.
A single program returns the entire prime factorization for every such input. -/
theorem factorizationFromExponentMultiple :
    ∃ code : ANTLocal.RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ (n : ℕ) (f : ℤ), 0 < n → f ≠ 0 → reducedTotient n ∣ f.natAbs →
        ExpectedWithin code [(n : ℤ), f] (FactorList n)
          (C * ((bitLength (n : ℤ) + bitLength f) : ℝ≥0∞)^d) storeC storeD :=
  sorry

theorem carmichaelFactorizationFromExponentMultiple :
    ∃ code : ANTLocal.RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ n : ℕ, IsCarmichael n →
        ExpectedWithin code [(n : ℤ)] (FactorList n)
          (C * (bitLength (n : ℤ) : ℝ≥0∞)^d) storeC storeD :=
  sorry

end Ch10
