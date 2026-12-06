/-
Authors: Yankun Wang
-/

module
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_8
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Exercise 14.5.5 (book Exercise 14.9): the companion matrix is invertible
exactly when the polynomial's constant coefficient is a unit. -/
@[expose] public section
namespace ANTLocal.Ch14
universe u
variable {R : Type u} [CommRing R]

theorem companion_isUnit_iff_constant_isUnit (f : Polynomial R)
    (u : Rˣ) (hu : f.leadingCoeff = (u : R)) (hd : 0 < f.natDegree) :
    IsUnit (companionRowMatrix f u) ↔ IsUnit (f.coeff 0) := by
  sorry
end ANTLocal.Ch14
