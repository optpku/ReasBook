/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Example_14_4_3_Vandermonde

/-!
# Example 14.4.3: the matrix of multi-point evaluation is a Vandermonde matrix

Shoup, Example 14.4.3: for points `x₁, …, x_k ∈ R`, the submodule `R[X]_{<k}` of polynomials of
degree less than `k` is an `R`-module with basis `S = {X ^ (i - 1)}_{i = 1}^{k}`, and `R^{1×k}`
has the standard basis `T`. The multi-point evaluation map
`ρ : R[X]_{<k} → R^{1×k}`, `g ↦ (g (x₁), …, g (x_k))`, is `R`-linear, and its matrix relative to
`S` and `T` is the `k × k` matrix `A` whose `(j, i)`-entry is `x_i ^ j`; such a matrix is called a
Vandermonde matrix.

The bundled linear map `ρ` is the reusable owner `Matrix.multiPointEval` of the directly
importable sibling module `Ch14.Example_14_4_3_Vandermonde`. `R[X]_{<k}` is
`Polynomial.degreeLT R k` with basis `Polynomial.degreeLT.basis R k`, `R^{1×k}` is `Fin k → R`
with standard basis `Pi.basisFun R (Fin k)`, and the Vandermonde matrix is mathlib's canonical
`Matrix.vandermonde x`. The row-convention matrix `Mat_{S,T}(ρ)` is
`LinearMap.toMatrixRow` of Definition 14.4.4.
-/

public section

open Polynomial

universe u

/-- Example 14.4.3. For points `x : Fin k → R`, the matrix `Mat_{S,T}(ρ)` of the multi-point
evaluation map `ρ : R[X]_{<k} → R^{1×k}`, relative to the monomial basis
`S = {X ^ (i - 1)}` and the standard basis `T` of `R^{1×k} = Fin k → R`, is the Vandermonde matrix
`Matrix.vandermonde x`: its `(j, i)`-entry is `x i ^ j`. -/
theorem multiPointEvaluation_toMatrix {R : Type u} [CommRing R] (k : ℕ) (x : Fin k → R) :
    LinearMap.toMatrixRow (Polynomial.degreeLT.basis R k) (Pi.basisFun R (Fin k))
        (Matrix.multiPointEval k x) =
      Matrix.transpose (Matrix.vandermonde x) :=
  sorry

/-- Example 14.4.3. The `(j, i)`-entry of the matrix `Mat_{S,T}(ρ)` of multi-point evaluation is
`x i ^ j`, the displayed entry of the Vandermonde matrix `A`. -/
theorem multiPointEvaluation_toMatrix_entry {R : Type u} [CommRing R] (k : ℕ) (x : Fin k → R)
    (j i : Fin k) :
    LinearMap.toMatrixRow (Polynomial.degreeLT.basis R k) (Pi.basisFun R (Fin k))
        (Matrix.multiPointEval k x) j i =
      x i ^ (j : ℕ) :=
  sorry
