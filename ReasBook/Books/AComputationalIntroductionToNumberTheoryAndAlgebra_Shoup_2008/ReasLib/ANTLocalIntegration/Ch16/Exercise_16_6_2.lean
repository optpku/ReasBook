/-
Authors: Yankun Wang
-/

module
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.NumberTheory.Zsqrtd.GaussianInt
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Algebra.Field.Subfield.Basic
@[expose] public section
namespace ANTLocal.Ch16
noncomputable def rationalGaussianSubalgebra : Subalgebra ℚ ℂ := Algebra.adjoin ℚ {Complex.I}
theorem gaussian_fractionField_within_complex :
    (∀ x : ℂ, x ∈ rationalGaussianSubalgebra ↔
      ∃ a b : GaussianInt, b ≠ 0 ∧
        x = GaussianInt.toComplex a / GaussianInt.toComplex b) ∧
    (∀ x : ℂ, x ∈ rationalGaussianSubalgebra ↔
      ∃ a b : ℚ, x = (a : ℂ) + (b : ℂ) * Complex.I) := by sorry

/-- The smallest subfield of the actual ambient complex field that contains the
Gaussian integers is the rational Gaussian subalgebra (PDF p. 448). -/
theorem gaussian_fractionField_eq_subfield_closure :
    (Subfield.closure (Set.range GaussianInt.toComplex) : Set ℂ) =
      (rationalGaussianSubalgebra : Set ℂ) := by
  sorry

end ANTLocal.Ch16
