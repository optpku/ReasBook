/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Theorem 16.17.11: unique factorization in `D[X]`

Source (Shoup, Theorem 16.43, packaged here as Theorem 16.17.11): if `D` is a UFD, then so is
`D[X]`. The theorem then implies that `ℤ[X]` is a UFD, and, applying it inductively, that the
multivariate rings `ℤ[X₁,…,Xₙ]` and `F[X₁,…,Xₙ]` (for every field `F`) are UFDs.

Translation: "UFD" is mathlib's Prop-valued class `UniqueFactorizationMonoid`, exactly the
vocabulary fixed by `Definition 16.17.1`, and the whole source claim is the canonical instance
`Polynomial.uniqueFactorizationMonoid` (`[CommRing D] [UniqueFactorizationMonoid D]`). The
inductive multivariate clause is the equally canonical `MvPolynomial.uniqueFactorizationMonoid`
(`[CommRing D] [UniqueFactorizationMonoid D]`, arbitrary index type `σ`). Both are recorded here
check-only, with the source corollaries as `example`s.
-/

open Polynomial

/- Theorem 16.17.11: if D is a UFD then so is D[X] -/
#check Polynomial.uniqueFactorizationMonoid
#check MvPolynomial.uniqueFactorizationMonoid
#check UniqueFactorizationMonoid

-- Corollaries stated in the source: `ℤ[X]` is a UFD, as is `F[X₁,…,Xₙ]` for every field `F`.
example : UniqueFactorizationMonoid ℤ[X] := inferInstance

example (F : Type u) [Field F] (n : ℕ) :
    UniqueFactorizationMonoid (MvPolynomial (Fin n) F) := inferInstance
