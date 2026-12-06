/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Conjecture_5_8_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_8_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_8_2_PrimeCount
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Exercise_5_8_1_LeastPrime
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch5.Theorem_5_6_1_LogarithmicIntegral
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Totient

@[expose] public section

namespace Nat

/-- Shoup §5.6. The Dirichlet-L-function hypothesis yields Conjecture 5.22
by Oesterlé for d ≥ 3, with the ordinary Riemann hypothesis covering d = 2. -/
theorem primesInAP_error_bound_of_dirichletGRH (hGRH : ANTLocal.Ch12.DirichletGRH) :
    primesInAP_error_bound := by
  sorry

/-- The improvement cited from Bach–Shallit Theorem 8.5.8 uses the extended Riemann hypothesis. -/
theorem exists_leastPrimeInAP_le_const_mul_totient_sq_log_sq
    (hGRH : ANTLocal.Ch12.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℕ, a.Coprime d →
      (leastPrimeInAP d a : ℝ) ≤ C * (d.totient : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 2 := by
  sorry

theorem exists_leastPrime_zmodEq_le_const_mul_totient_sq_log_sq
    (hGRH : ANTLocal.Ch12.DirichletGRH) :
    ∃ C : ℝ, 0 < C ∧ ∀ d : ℕ, 2 ≤ d → ∀ a : ℤ, IsCoprime a (d : ℤ) →
      ∃ p : ℕ, p.Prime ∧ (p : ℤ) ≡ a [ZMOD d] ∧
        (p : ℝ) ≤ C * (d.totient : ℝ) ^ 2 * (Real.log (d : ℝ)) ^ 2 := by
  sorry

end Nat
