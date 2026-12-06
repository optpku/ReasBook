/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_15
@[expose] public section
namespace ANTLocal.Ch16.Gaussian.Exercise_16_17_16
theorem gaussian_extended_gcd :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, ∃ d s t : GaussianInt,
        IsGCD a b d ∧ a*s+b*t=d ∧
        inputLength s ≤ C*max (inputLength a) (inputLength b) ∧
        inputLength t ≤ C*max (inputLength a) (inputLength b) ∧
        ANTLocal.IntRAM.ComputesWithin code (pairInput a b)
          [d.re,d.im,s.re,s.im,t.re,t.im]
          (C*(max (inputLength a) (inputLength b))^3) C D := by sorry
end ANTLocal.Ch16.Gaussian.Exercise_16_17_16
