/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.GCDMonoid.Basic
public import Mathlib.FieldTheory.Separable

/-!
# Theorem 19.1.1: square-free polynomials over a field

An element of `F[X]` is square-free whenever it is relatively prime to its
formal derivative `f.derivative`.
-/

public section

universe u

open Polynomial

namespace Polynomial

/-- Theorem 19.1.1: if `F` is a field and `f ∈ F[X]` with `gcd (f, D(f)) = 1`,
i.e. `f` and its formal derivative `f.derivative` are relatively prime
(`IsRelPrime f f.derivative`, meaning every common divisor is a unit), then `f`
is square-free. -/
theorem Squarefree.of_isRelPrime_derivative {F : Type u} [Field F] (f : F[X])
    (h : IsRelPrime f f.derivative) : Squarefree f := by
      exact ((Polynomial.separable_def f).mpr h.isCoprime).squarefree

/-- Theorem 19.1.1: if `F` is a field and `f ∈ F[X]` with `gcd (f, D(f)) = 1`
expressed as the gcd in `F[X]` being a unit, then `f` is square-free. The
`DecidableEq F` hypothesis is needed to obtain the Euclidean gcd structure on
`F[X]`. -/
theorem squarefree_of_isUnit_gcd_derivative {F : Type u} [Field F] [DecidableEq F]
    (f : F[X]) (h : IsUnit (EuclideanDomain.gcd f f.derivative)) : Squarefree f := by
      exact ((Polynomial.separable_def f).mpr (EuclideanDomain.gcd_isUnit_iff.mp h)).squarefree

end Polynomial
