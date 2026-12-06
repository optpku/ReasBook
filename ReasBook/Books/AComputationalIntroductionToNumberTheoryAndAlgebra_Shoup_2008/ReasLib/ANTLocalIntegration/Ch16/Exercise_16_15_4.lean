/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Exercise_16_15_3
@[expose] public section
open Polynomial
open scoped BigOperators
namespace ANTLocal.Ch16.Reversed
theorem logarithmic_derivative_powerSums {R : Type*} [CommRing R] {l : ℕ}
    (a : Fin l → R) :
    let f : R[X] := ∏ i, (Polynomial.X - Polynomial.C (a i))
    ∃ invf : Series R, polynomialMap R f * invf = 1 ∧
      polynomialMap R f.derivative * invf = ∑ i, geometricInverse (a i) ∧
      (∀ j : ℕ, 0 < j →
        coeff (polynomialMap R f.derivative * invf) (-(j : ℤ)) = ∑ i, a i ^ (j - 1)) ∧
      (∀ j : ℤ, 0 ≤ j → coeff (polynomialMap R f.derivative * invf) j = 0) := by sorry
end ANTLocal.Ch16.Reversed
