/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_14
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
def IsGCD (a b d : GaussianInt) : Prop :=
  d ∣ a ∧ d ∣ b ∧ ∀ c : GaussianInt, c ∣ a → c ∣ b → c ∣ d
theorem gaussian_euclidean_gcd :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, ∃ d : GaussianInt, IsGCD a b d ∧
        ANTLocal.IntRAM.ComputesWithin code (pairInput a b) (integerOutput d)
          (C*(max (inputLength a) (inputLength b))^3) C D := by sorry
end ANTLocal.Ch16.Gaussian
