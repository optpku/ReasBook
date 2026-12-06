/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_18
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
theorem irreducible_lies_over_unique_prime (z : GaussianInt) (hz : Irreducible z) :
    ∃! p : ℕ, Nat.Prime p ∧ z ∣ (p : GaussianInt) := by sorry
theorem split_prime (p : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 1) :
    ∃ z : GaussianInt, (p : GaussianInt) = z * star z ∧
      Irreducible z ∧ Irreducible (star z) ∧ ¬ Associated z (star z) := by sorry
theorem inert_prime (p : ℕ) (hp : Nat.Prime p) (h4 : p % 4 = 3) :
    Irreducible (p : GaussianInt) := by sorry
end ANTLocal.Ch16.Gaussian
