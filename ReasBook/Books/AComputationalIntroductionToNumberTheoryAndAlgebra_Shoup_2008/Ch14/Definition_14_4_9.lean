/-
Authors: Yankun Wang
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_4_3_Vandermonde

/-!
# Vandermonde matrices (Definition 14.4.9)

Shoup, §14.2 "Matrices and linear maps": the `k × k` matrix `A = (x_j^(i - 1))_{1 ≤ i, j ≤ k}`
displayed in Example 14.4.3 as the matrix of the multi-point evaluation map with respect to the
monomial and standard bases is called a *Vandermonde matrix*.

The named object is mathlib's `Matrix.vandermonde x`, whose `(i, j)`-entry is `x i ^ (j : ℕ)`,
indexed by `Fin k`: row `i` is the evaluation point `x i`, column `j` is the monomial degree `j`.
The source's displayed matrix, with evaluation points as columns, is its transpose, as recorded by
`Matrix.multiPointEval_toMatrix` of Example 14.4.3. The labeled entry below is a canonical `#check`
block naming `Matrix.vandermonde`, followed by the basis-entry companion.
-/

public section

open Polynomial

universe u

namespace Matrix

variable {R : Type u} [CommRing R]

/- Definition 14.4.9: the `k × k` matrix `A = (x_j^(i - 1))_{1 ≤ i, j ≤ k}` of Example 14.4.3 is
a *Vandermonde matrix*. In Lean it is mathlib's `Matrix.vandermonde x`, whose `(i, j)`-entry is
`x i ^ (j : ℕ)`: row `i` is the point `x i` and column `j` the monomial degree `j`. The source's
displayed column-point matrix is the transposed view, recorded by `Matrix.multiPointEval_toMatrix`
of Example 14.4.3. -/

#check (Matrix.vandermonde : (Fin 3 → R) → Matrix (Fin 3) (Fin 3) R)
#check (Matrix.multiPointEval_toMatrix :
  ∀ (k : ℕ) (x : Fin k → R), LinearMap.toMatrix (Polynomial.degreeLT.basis R k)
    (Pi.basisFun R (Fin k)) (multiPointEval k x) = Matrix.vandermonde x)

/-- The `(i, j)`-entry of `Matrix.vandermonde x` is `x i ^ j`, i.e. `x_b^(a - 1)` under the
source's 1-based indices. -/
theorem vandermonde_apply_eq (k : ℕ) (x : Fin k → R) (i j : Fin k) :
    Matrix.vandermonde x i j = x i ^ (j : ℕ) :=
  sorry


/-- In the source convention the evaluation point indexes columns. -/
theorem source_vandermonde_entry (k : ℕ) (x : Fin k → R) (i j : Fin k) :
    Matrix.transpose (Matrix.vandermonde x) i j = x j ^ (i : ℕ) := by sorry

end Matrix
