/-
Authors: Yankun Wang
-/

module
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.EuclideanDomain.Defs
public import Mathlib.Algebra.Polynomial.Basic
@[expose] public section
namespace ANTLocal.Ch16.Eisenstein
noncomputable def omega : ℂ := (-1 + Complex.I * Real.sqrt 3) / 2
noncomputable def ring : Subalgebra ℤ ℂ := Algebra.adjoin ℤ {omega}
noncomputable def generator : ring := ⟨omega, Algebra.subset_adjoin (Set.mem_singleton omega)⟩
theorem omega_relations : omega ^ 2 = -1 - omega ∧ omega ^ 3 = 1 := by sorry
theorem membership (x : ℂ) : x ∈ ring ↔ ∃ a b : ℤ, x = a + b * omega := by sorry
theorem integralDomain : IsDomain ring := by sorry
theorem units (x : ring) : IsUnit x ↔
    x = 1 ∨ x = -1 ∨ x = generator ∨ x = -generator ∨
      x = generator ^ 2 ∨ x = -(generator ^ 2) := by sorry
theorem euclideanDomain : ∃ e : EuclideanDomain ring,
    e.toCommRing = (inferInstance : CommRing ring) := by sorry

/-- The other root of the quadratic factor is the square of ω (PDF p. 473). -/
theorem cube_roots_and_factorization :
    let X : Polynomial ℂ := Polynomial.X
    X ^ 3 - 1 = (X - 1) * (X ^ 2 + X + 1) ∧
      omega ^ 2 = (-1 - Complex.I * Real.sqrt 3) / 2 ∧
      ∀ z : ℂ, z ^ 3 = 1 ↔ z = 1 ∨ z = omega ∨ z = omega ^ 2 := sorry

end ANTLocal.Ch16.Eisenstein
