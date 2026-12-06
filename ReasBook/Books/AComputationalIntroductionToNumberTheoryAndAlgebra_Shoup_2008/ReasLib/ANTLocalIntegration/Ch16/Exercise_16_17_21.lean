/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_19
@[expose] public section
namespace ANTLocal.Ch16.Gaussian.Exercise_16_17_21
theorem gaussian_extended_gcd :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, ∃ d s t : GaussianInt,
        IsGCD a b d ∧ a*s+b*t=d ∧
        inputLength s ≤ C*max (inputLength a) (inputLength b) ∧
        inputLength t ≤ C*max (inputLength a) (inputLength b) ∧
        ANTLocal.IntRAM.ComputesWithin code (pairInput a b)
          [d.re,d.im,s.re,s.im,t.re,t.im]
          (C*(max (inputLength a) (inputLength b))^2) C D := by sorry

/-- With nonzero inputs, extending the printed π-ary loop returns that loop's
actual gcd representative along with the Bézout coefficients. -/
theorem gaussian_extended_pi_ary_gcd :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, a ≠ 0 → b ≠ 0 →
        ∃ t : ℕ, ∃ s v : GaussianInt,
          let d := binaryResult a b t
          let n := max (inputLength a) (inputLength b)
          (binaryTrace a b t).2 = 0 ∧ IsGCD a b d ∧ a * s + b * v = d ∧
            inputLength s ≤ C * n ∧ inputLength v ≤ C * n ∧
            ANTLocal.IntRAM.ComputesWithin code (pairInput a b)
              [d.re, d.im, s.re, s.im, v.re, v.im] (C * n ^ 2) C D := sorry

end ANTLocal.Ch16.Gaussian.Exercise_16_17_21
