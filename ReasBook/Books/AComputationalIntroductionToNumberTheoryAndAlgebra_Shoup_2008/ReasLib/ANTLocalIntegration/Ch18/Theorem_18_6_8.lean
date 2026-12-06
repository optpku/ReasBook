/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch18.Definition_18_6_4
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Charpoly.Basic
@[expose] public section
namespace ANTLocal.Ch18
/-- Shoup, printed Theorem 18.13. The characteristic polynomial is monic of degree the
dimension and annihilates the endomorphism. Its minimal polynomial divides this polynomial. -/
theorem operator_minpoly_degree_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    [FiniteDimensional F V] (hV : 0 < Module.finrank F V) (t : Module.End F V) :
    minpoly F t ≠ 0 ∧ (minpoly F t).natDegree ≤ Module.finrank F V := by
  refine ⟨minpoly.ne_zero (LinearMap.isIntegral t), ?_⟩
  rw [← t.charpoly_natDegree]
  exact Polynomial.natDegree_le_of_dvd t.minpoly_dvd_charpoly t.charpoly_monic.ne_zero
end ANTLocal.Ch18
