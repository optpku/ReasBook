/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Data.Matrix.Basic

/-! Definition 14.4.8. The source uses row coordinates: ones on the
superdiagonal and normalized negative coefficients on the last row. -/
@[expose] public section
namespace ANTLocal.Ch14
universe u
variable {R : Type u} [CommRing R]

def companionRowMatrix (f : Polynomial R) (u : Rˣ) :
    Matrix (Fin f.natDegree) (Fin f.natDegree) R :=
  fun i j => if (i : ℕ) + 1 = f.natDegree then
      -(f.coeff j) * (↑(u⁻¹) : R)
    else if (j : ℕ) = (i : ℕ) + 1 then 1 else 0

theorem companionRowMatrix_last_row (f : Polynomial R) (u : Rˣ)
    (i j : Fin f.natDegree) (hi : (i : ℕ) + 1 = f.natDegree) :
    companionRowMatrix f u i j = -(f.coeff j) * (↑(u⁻¹) : R) := by
  simp [companionRowMatrix, hi]
end ANTLocal.Ch14
