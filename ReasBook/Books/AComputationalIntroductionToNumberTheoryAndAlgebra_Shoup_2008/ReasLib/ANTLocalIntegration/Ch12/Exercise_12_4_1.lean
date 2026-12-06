/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_2_1
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch12.Exercise_12_6_4_CRT

/-! Shoup §12.4.3: testing quadratic residuosity for an odd composite modulus. -/

public section

theorem exercise_12_4_1_square_iff_prime_factors {n : ℕ} (hn : n ≠ 0) (hn_odd : Odd n) (a : ℤ) :
    jacobiSym.IsQuadraticResidue a n ↔
      ∀ p ∈ n.primeFactors, jacobiSym.IsQuadraticResidue a p := by sorry

theorem exercise_12_4_1_jacobi_neg_one (n : ℕ) (a : ℤ) (h : jacobiSym a n = -1) :
    ¬ jacobiSym.IsQuadraticResidue a n := by sorry

theorem exercise_12_4_1_jacobi_zero (n : ℕ) [NeZero n] (a : ℤ) (h : jacobiSym a n = 0) :
    ¬ jacobiSym.IsQuadraticResidue a n := by sorry

theorem exercise_12_4_1_jacobi_one_no_conclusion (a : ℤ) (ha : a ≡ 2 [ZMOD 15]) :
    jacobiSym a 15 = 1 ∧ ¬ jacobiSym.IsQuadraticResidue a 15 := by sorry

end
