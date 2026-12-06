/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_18
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ANTLocal.IntRAM
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
def magnitude (a : GaussianInt) : ℕ := max a.re.natAbs a.im.natAbs
def inputLength (a : GaussianInt) : ℕ := max 1 (magnitude a).size
def pairInput (a b : GaussianInt) : List ℤ := [a.re,a.im,b.re,b.im]
def integerOutput (a : GaussianInt) : List ℤ := [a.re,a.im]
theorem gaussian_basic_algorithms :
    ∃ (mCode normCode addCode mulCode divCode : ANTLocal.IntRAM.Program)
      (C D : ℕ), 0 < C ∧
      (∀ a : GaussianInt,
        ANTLocal.IntRAM.ComputesWithin mCode [a.re,a.im] [(magnitude a : ℤ)]
          (C*inputLength a) C D ∧
        ANTLocal.IntRAM.ComputesWithin normCode [a.re,a.im] [Zsqrtd.norm a]
          (C*(inputLength a)^2) C D) ∧
      (∀ a b : GaussianInt,
        ANTLocal.IntRAM.ComputesWithin addCode (pairInput a b) (integerOutput (a+b))
          (C*(inputLength a+inputLength b)) C D ∧
        ANTLocal.IntRAM.ComputesWithin mulCode (pairInput a b) (integerOutput (a*b))
          (C*inputLength a*inputLength b) C D) ∧
      ∀ a b : GaussianInt, b ≠ 0 → ∃ k r : GaussianInt,
        a=b*k+r ∧ 2*Zsqrtd.norm r ≤ Zsqrtd.norm b ∧
        Zsqrtd.norm k * Zsqrtd.norm b ≤ 4*Zsqrtd.norm a ∧
        ANTLocal.IntRAM.ComputesWithin divCode (pairInput a b)
          [k.re,k.im,r.re,r.im] (C*inputLength a*inputLength b) C D := by sorry
end ANTLocal.Ch16.Gaussian
