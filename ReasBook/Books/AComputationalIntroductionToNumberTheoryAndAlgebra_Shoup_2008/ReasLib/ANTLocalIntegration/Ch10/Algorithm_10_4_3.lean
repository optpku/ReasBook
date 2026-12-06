/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.ExponentFactoring
/-! Recursive complete factorization reuses the SAME supplied nonzero
exponent multiple in each branch. Exact deterministic primality testing
gives zero error; using Miller–Rabin is an optional bounded-error variant.
Even integers and proper powers are handled before the odd split trial. -/
@[expose] public section
noncomputable section
open scoped ENNReal
namespace ANTLocal.Ch10.RecursiveExponentFactoring
open ANTLocal.ExponentFactoring ANTLocal.IntRAM ANTLocal.RandomIntRAM
theorem same_multiple_in_both_branches (n d f : ℕ) (hn : 0<n) (hd : d∣n)
    (hf : reducedTotient n∣f) :
    reducedTotient d∣f ∧ reducedTotient (n/d)∣f := by
  have hdiv : n / d ∣ n := ⟨d, (Nat.div_mul_cancel hd).symm⟩
  exact ⟨(ArithmeticFunction.carmichael_dvd hd).trans hf,
    (ArithmeticFunction.carmichael_dvd hdiv).trans hf⟩
theorem complete_factoring_program :
    ∃ code : RandomIntRAM.Program, ∃ C d storeC storeD : ℕ, 0<C ∧
      ∀ n f : ℕ, 0<n → 0<f → reducedTotient n∣f →
        ExpectedWithin code [(n:ℤ),(f:ℤ)] (FactorList n)
          (C*((bitLength (n:ℤ)+bitLength (f:ℤ)):ℝ≥0∞)^d) storeC storeD := by sorry
end ANTLocal.Ch10.RecursiveExponentFactoring
