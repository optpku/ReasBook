/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic

/-! Example 13.3.11: reduction modulo a polynomial with unit leading coefficient
identifies the quotient with the polynomials of smaller degree, then with coefficient tuples. -/
@[expose] public section
namespace ANTLocal.Ch13
universe u
variable {R : Type u} [CommRing R]

theorem smaller_degree_quotient_equiv (f : Polynomial R)
    (hf : f ≠ 0) (hu : IsUnit f.leadingCoeff) :
    ∃ e : Polynomial.degreeLT R f.natDegree ≃ₗ[R] AdjoinRoot f,
      ∀ g, e g = AdjoinRoot.mk f (g : Polynomial R) := by
  sorry

noncomputable def smallerDegreeCoordinates (n : ℕ) :
    Polynomial.degreeLT R n ≃ₗ[R] (Fin n → R) :=
  Polynomial.degreeLTEquiv R n

theorem smallerDegreeCoordinates_value (n : ℕ) (g : Polynomial.degreeLT R n) (i : Fin n) :
    smallerDegreeCoordinates n g i = (g : Polynomial R).coeff i := by
  rfl
end ANTLocal.Ch13
