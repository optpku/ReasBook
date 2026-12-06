/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.LinearAlgebra.Basis.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly

/-!
# Remark 17.11.1 (source §18 "Linearly generated sequences and applications"): scope of the chapter

Shoup opens the chapter on linearly generated sequences and their applications by announcing its
program:

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 504.





This is a chapter-introduction remark: it asserts no theorem, defines no object, and introduces no
quantifier or hypothesis, so it introduces no declaration of its own. The formal owner of the
chapter's mathematics is the later definition of a linearly generated sequence together with the
generating-polynomial and sparse-linear-system algorithm items; the concrete recurrence order,
generating polynomial and coefficient ring are fixed there, not here. Accordingly this file is a
check-only bridge recording the canonical mathematical toolkit the chapter relies on: polynomial
arithmetic over a coefficient ring, the monicness and degree of powers of `X`, freeness of a vector
space over a division ring, and the representation of a linear map by a matrix in chosen bases. No
cost, complexity or probability statement is formalized at this label, since none is made in the
remark.
-/

open Polynomial Module

public section

universe u

/- Remark 17.11.1: the "arithmetic of polynomials" half of the interplay, namely that `X` is a
monic polynomial over any `Semiring` and that `X ^ n` has degree `n` over any nontrivial
`Semiring`. -/
#check (@Polynomial.monic_X : ∀ {R : Type u} [Semiring R], (X : R[X]).Monic)
#check (@Polynomial.natDegree_X_pow : ∀ {R : Type u} [Semiring R] [Nontrivial R] (n : ℕ),
  (X ^ n : R[X]).natDegree = n)

/- Remark 17.11.1: the "linear algebra" half of the interplay, namely that a module over a division
ring is free, and that a linear map between finite free modules is represented by a matrix once
bases are chosen. -/
#check (@Module.Free.of_divisionRing : ∀ (K V : Type u) [DivisionRing K] [AddCommGroup V]
  [Module K V], Module.Free K V)
#check (@LinearMap.toMatrix : ∀ {R : Type u} [CommSemiring R] {m n : Type u} [Fintype n] [Finite m]
  [DecidableEq n] {M₁ M₂ : Type u} [AddCommMonoid M₁] [AddCommMonoid M₂] [Module R M₁]
  [Module R M₂], Basis n R M₁ → Basis m R M₂ → (M₁ →ₗ[R] M₂) ≃ₗ[R] Matrix m n R)

end
