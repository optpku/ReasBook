/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_17_19
@[expose] public section
namespace ANTLocal.Ch16.Gaussian
theorem pi_ary_initialization (a b : GaussianInt) :
    binaryTrace a b 0=(a/(pi^commonPiOrder a b),b/(pi^commonPiOrder a b)) := rfl
theorem pi_ary_loop (a b : GaussianInt) (t : ℕ) :
    binaryTrace a b (t+1)=
      if (binaryTrace a b t).2=0 then binaryTrace a b t
      else subtractPair (preparedPair (binaryTrace a b t)) := rfl
theorem adjustment_spec (a b : GaussianInt) (ha : a ≠ 0) (hb : b ≠ 0)
    (hpa : ¬ pi ∣ a) (hpb : ¬ pi ∣ b) :
    basicUnit (adjustment a b) ∧ congruent (2*pi) b (adjustment a b*a) := by sorry
end ANTLocal.Ch16.Gaussian
