/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_19
public import Mathlib.Analysis.SpecialFunctions.Sqrt
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
noncomputable def productMagnitude (p : GaussianInt × GaussianInt) : ℝ :=
  Real.sqrt (((Zsqrtd.norm p.1*Zsqrtd.norm p.2 : ℤ):ℝ))
theorem pi_ary_contraction (p : GaussianInt × GaussianInt)
    (ha : p.1 ≠ 0) (hb : p.2 ≠ 0) :
    productMagnitude (subtractPair (preparedPair p)) ≤
      (1+Real.sqrt 2)*productMagnitude (preparedPair p) ∧
    productMagnitude (preparedPair (binaryIteration p)) ≤
      productMagnitude (subtractPair (preparedPair p))/(2*Real.sqrt 2) := by sorry
theorem gaussian_pi_ary_correctness_and_cost :
    ∃ (code : ANTLocal.IntRAM.Program) (C D : ℕ), 0 < C ∧
      ∀ a b : GaussianInt, a ≠ 0 → b ≠ 0 → ∃ t : ℕ,
        (binaryTrace a b t).2=0 ∧ IsGCD a b (binaryResult a b t) ∧
        ANTLocal.IntRAM.ComputesWithin code (pairInput a b) (integerOutput (binaryResult a b t))
          (C*(max (inputLength a) (inputLength b))^2) C D := by sorry
end ANTLocal.Ch16.Gaussian
