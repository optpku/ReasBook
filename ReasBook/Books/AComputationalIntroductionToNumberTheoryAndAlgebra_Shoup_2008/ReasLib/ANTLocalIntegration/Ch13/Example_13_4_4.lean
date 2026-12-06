/-
Authors: Yankun Wang
-/

module
public import Mathlib.RingTheory.AdjoinRoot

/-! Example 13.4.4: 1, ξ, ..., ξ^(degree f-1) is an R-basis of R[X]/(f). -/
@[expose] public section
namespace ANTLocal.Ch13
universe u
variable {R : Type u} [CommRing R]

theorem quotient_power_basis_exists (f : Polynomial R)
    (hf : f ≠ 0) (hu : IsUnit f.leadingCoeff) :
    ∃ b : Module.Basis (Fin f.natDegree) R (AdjoinRoot f),
      ∀ i, b i = (AdjoinRoot.root f) ^ (i : ℕ) := by
  sorry
end ANTLocal.Ch13
