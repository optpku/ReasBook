/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_8_4_RowSpace

/-!
# Notation 14.7.1: row spaces under invertible left multiplication

Shoup, §14.8 "Computing the image and kernel". In the row-reduction setup `B = X * A`
with `X` an invertible `m × m` matrix, the row space of `B` equals the row space of `A`:
`v ᵥ* B = (v ᵥ* X) ᵥ* A` gives one containment, and `A = X⁻¹ * B` gives the other.
-/

public section

open Matrix

namespace Ch14

universe u

variable {F : Type u} [Field F] {m n : ℕ}

/-- Notation 14.7.1: if `X` is an invertible `m × m` matrix and `B = X * A`, then the row space of
`B` is the same as the row space of `A`. -/
theorem rowSpace_mul_eq_of_isUnit
    (X : Matrix (Fin m) (Fin m) F) (A : Matrix (Fin m) (Fin n) F) (hX : IsUnit X) :
    rowSpace (X * A) = rowSpace A := sorry

/-- Notation 14.7.1: every row-space member of `B = X * A` is obtained by multiplying a row-space
member of `A` on the left by `X`, and conversely. -/
theorem rowSpace_mul_iff_of_isUnit
    (X : Matrix (Fin m) (Fin m) F) (A : Matrix (Fin m) (Fin n) F) (hX : IsUnit X)
    (v : Fin m → F) :
    v ᵥ* (X * A) ∈ rowSpace A ↔ v ᵥ* A ∈ rowSpace A := sorry

end Ch14

end
