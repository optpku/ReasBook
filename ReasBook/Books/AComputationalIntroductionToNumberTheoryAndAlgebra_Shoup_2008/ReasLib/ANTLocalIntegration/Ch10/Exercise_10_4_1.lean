/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.RandomIntRAM

@[expose] public section
open scoped ENNReal
namespace Ch10
open ANTLocal.ExponentFactoring ANTLocal.RandomIntRAM ANTLocal.IntRAM

/-- Printed Exercise 10.12. The gcd condition concerns the prime factors of
the orders of the square subgroups. The algorithm takes only n and t as input. -/
theorem exercise_10_4_1_factor_safe_prime_product :
    ∃ code : ANTLocal.RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0 < C ∧
      ∀ (p q p' q' ell : ℕ) (t : ℤ),
        p.Prime → q.Prime → p'.Prime → q'.Prime → p ≠ q →
        p = 2 * p' + 1 → q = 2 * q' + 1 →
        p.size = ell → q.size = ell → Nat.gcd t.natAbs (p' * q') ≠ 1 →
        ExpectedWithin code [((p * q : ℕ) : ℤ), t] (FactorList (p * q))
          (C * ((bitLength ((p * q : ℕ) : ℤ) + bitLength t) : ℝ≥0∞)^d) storeC storeD :=
  sorry

end Ch10
