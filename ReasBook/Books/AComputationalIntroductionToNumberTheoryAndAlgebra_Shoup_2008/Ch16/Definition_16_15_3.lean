/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_2
@[expose] public section
open Polynomial
namespace ANTLocal.Ch16.Reversed
noncomputable def floor {R : Type*} [CommRing R] (g : Series R) : R[X] :=
  ∑ n ∈ Finset.range ((-g.order).toNat + 1), Polynomial.monomial n (coeff g n)
theorem floor_coeff {R : Type*} [CommRing R] (g : Series R) (n : ℕ) :
    (floor g).coeff n = coeff g n := by sorry
theorem floor_polynomial {R : Type*} [CommRing R] (p : R[X]) :
    floor (polynomialMap R p) = p := by sorry
end ANTLocal.Ch16.Reversed
