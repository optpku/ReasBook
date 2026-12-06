/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch16.Definition_16_15_2
@[expose] public section
namespace ANTLocal.Ch16.Reversed
noncomputable def X (R : Type*) [CommRing R] : Series R := HahnSeries.single (-1) 1
noncomputable def invX (R : Type*) [CommRing R] : Series R := HahnSeries.single 1 1
theorem variable_and_polynomial_embedding (R : Type*) [CommRing R] :
    X R * invX R = 1 ∧ invX R * X R = 1 ∧
      polynomialMap R Polynomial.X = X R ∧ Function.Injective (polynomialMap R) := by sorry
/-- Reinterpret an ordinary Laurent series in T as a reversed series in X with T=X⁻¹. -/
noncomputable def reinterpret (R : Type*) [CommRing R] : LaurentSeries R ≃ₐ[R] Series R := AlgEquiv.refl
theorem reinterpret_variable (R : Type*) [CommRing R] :
    reinterpret R (HahnSeries.single 1 1) = invX R := rfl
end ANTLocal.Ch16.Reversed
