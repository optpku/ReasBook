/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Algorithm_18_4_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Remark_18_4_5
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Exercise_18_4_2

/-! The just-in-time implementation uses a single orbit vector at a time.
Storing the 2ℓ input orbit vectors instead takes 2ℓ² field entries. -/

@[expose] public section
namespace GeneratingPolynomial

def warehouseOrbitFields (ell : ℕ) : ℕ := 2 * ell * ell

theorem warehouseOrbitFields_eq (ell : ℕ) :
    warehouseOrbitFields ell = (2 * ell) * ell := rfl

end GeneratingPolynomial

#check ANTLocal.Ch18.linear_orbit_minpoly_algorithm
#check ANTLocal.Ch18.polynomial_orbit_evaluation_strategies
