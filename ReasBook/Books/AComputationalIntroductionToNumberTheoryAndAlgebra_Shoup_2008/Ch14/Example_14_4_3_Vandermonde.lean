/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Algebra.Polynomial.Eval.SMul
public import Mathlib.LinearAlgebra.Vandermonde
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch14.Definition_14_4_4

/-!
# The multi-point evaluation map of Shoup, Example 14.4.3

For a commutative ring `R`, points `x : Fin k → R` and the submodule `R[X]_{<k} =
Polynomial.degreeLT R k` with its monomial basis `Polynomial.degreeLT.basis R k`, this module owns
the bundled `R`-linear multi-point evaluation map
`ρ (g) = (g (x 0), …, g (x (k - 1)))` into the standard row-vector space `Fin k → R`. Its matrix
relative to the monomial basis and the standard basis is the mathlib Vandermonde matrix
`Matrix.vandermonde x`, whose `(i, j)`-entry is `x i ^ j`. The source-facing
`Example 14.4.3` statement lives in `Ch14.Example_14_4_3`.
-/

public section

open Polynomial

universe u

namespace Matrix

variable {R : Type u} [CommRing R]

/-- The multi-point evaluation map `ρ : R[X]_{<k} → (Fin k → R)`, `g ↦ (g (x i))ᵢ`, bundled as an
`R`-linear map: it is the product of the point evaluations `Polynomial.leval (x i)` restricted to
`Polynomial.degreeLT R k`. -/
noncomputable def multiPointEval (k : ℕ) (x : Fin k → R) :
    Polynomial.degreeLT R k →ₗ[R] (Fin k → R) :=
  LinearMap.pi (fun i ↦ (Polynomial.leval (x i)).comp (Polynomial.degreeLT R k).subtype)

/-- Companion value rule: `multiPointEval R k x g` at `i` is `g` evaluated at the point `x i`. -/
theorem multiPointEval_apply (k : ℕ) (x : Fin k → R) (g : Polynomial.degreeLT R k)
    (i : Fin k) :
    multiPointEval k x g i = Polynomial.eval (x i) (g : Polynomial R) :=
  sorry

/-- Companion basis rule: the image of the monomial `X ^ i` of the source basis under
`multiPointEval R k x` has `j`-th entry `x j ^ i`, the entries of the Vandermonde matrix. -/
theorem multiPointEval_basis (k : ℕ) (x : Fin k → R) (i j : Fin k) :
    multiPointEval k x ((Polynomial.degreeLT.basis R k) i) j = x j ^ (i : ℕ) :=
  sorry

/-- Companion matrix claim in the project row-vector convention: row `i` is the coordinate row of
`g ↦ (g (x j))ⱼ` applied to `X ^ i`, so the `(i, j)`-entry is `x j ^ i`; this is the mathlib
Vandermonde matrix `(Matrix.vandermonde x)ᵀ`. -/
theorem multiPointEval_toMatrixRow (k : ℕ) (x : Fin k → R) :
    LinearMap.toMatrixRow (Polynomial.degreeLT.basis R k) (Pi.basisFun R (Fin k))
        (multiPointEval k x) =
      Matrix.transpose (Matrix.vandermonde x) :=
  sorry

/-- Companion displayed-matrix claim: relative to the monomial basis (rows) and the standard
basis (columns), the source's displayed matrix `A j i = x i ^ j` is the transpose of
`Matrix.vandermonde x`. -/
theorem multiPointEval_toMatrix (k : ℕ) (x : Fin k → R) :
    LinearMap.toMatrix (Polynomial.degreeLT.basis R k) (Pi.basisFun R (Fin k))
        (multiPointEval k x) =
      Matrix.vandermonde x :=
  sorry

/-- Companion row-action law: multiplying the coefficient vector of `g` on the right by
`(Matrix.vandermonde x)ᵀ` yields the multi-point evaluation of `g`. -/
theorem multiPointEval_mulVec (k : ℕ) (x : Fin k → R) (g : Polynomial.degreeLT R k) :
    (Polynomial.degreeLT.basis R k).repr g ᵥ* Matrix.transpose (Matrix.vandermonde x) =
      multiPointEval k x g :=
  sorry

end Matrix
