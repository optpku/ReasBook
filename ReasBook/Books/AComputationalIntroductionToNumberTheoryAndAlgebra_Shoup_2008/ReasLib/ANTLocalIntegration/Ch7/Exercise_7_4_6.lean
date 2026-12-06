/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.RingDivision
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch7.Definition_7_4_2_Multiplicity

@[expose] public section

universe u
namespace Ch7

/-- Multiplicity in the source has value infinity at the zero polynomial. -/
theorem exercise_7_4_6_rootMultiplicity_mul {D : Type u} [CommRing D] [IsDomain D]
    (g h : Polynomial D) (x : D) :
    Ch7.rootMultiplicity x (g * h) = Ch7.rootMultiplicity x g + Ch7.rootMultiplicity x h := by
  sorry

theorem exercise_7_4_6_rootMultiplicity_mul_eq_zero {D : Type u} [CommRing D] [IsDomain D]
    (g h : Polynomial D) (x : D) (hgh : g * h = 0) :
    Ch7.rootMultiplicity x (g * h) = ⊤ := by
  sorry

end Ch7
