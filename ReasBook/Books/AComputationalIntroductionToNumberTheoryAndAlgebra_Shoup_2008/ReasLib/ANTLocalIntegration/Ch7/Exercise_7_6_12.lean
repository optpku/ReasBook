/-
Authors: Yankun Wang
-/

module

public import Mathlib.RingTheory.Polynomial.Quotient
public import Mathlib.RingTheory.Ideal.Span
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.QuotientRing

/-!
# Exercise 7.6.12: constant quotients of `ℤ[X]`

Source (printed as `EXERCISE 7.57`): for a positive integer `n` there are ring isomorphisms
`ℤ[X] ⧸ (n) ≅ (ZMod n)[X]`, `ℤ[X] ⧸ (X) ≅ ℤ` and `ℤ[X] ⧸ (X, n) ≅ ZMod n`. Each clause is stated
as its own existence theorem; the underlying equivalences come from mathlib's
`Ideal.polynomialQuotientEquivQuotientPolynomial`, `Polynomial.quotientSpanXSubCAlgEquiv`,
`Polynomial.quotientSpanCXSubCAlgEquiv` and `Int.quotientSpanNatEquivZMod`.
-/

open Polynomial

@[expose] public section

namespace Ch7.Exercise_7_6_12

/-- Exercise 7.6.12 (1): for a positive integer `n`, the quotient `ℤ[X] ⧸ (n)` is ring-isomorphic
to `(ZMod n)[X]`. -/
theorem quotientModN_ringEquiv (n : ℕ) (hn : 0 < n) :
    Nonempty (RingEquiv (ℤ[X] ⧸ Ideal.span ({(n : ℤ[X])} : Set ℤ[X])) ((ZMod n)[X])) :=
  sorry

/-- Exercise 7.6.12 (2): the quotient `ℤ[X] ⧸ (X)` is ring-isomorphic to `ℤ`. -/
theorem quotientX_ringEquiv :
    Nonempty (RingEquiv (ℤ[X] ⧸ Ideal.span ({(X : ℤ[X])} : Set ℤ[X])) ℤ) :=
  sorry

/-- Exercise 7.6.12 (3): for a positive integer `n`, the quotient `ℤ[X] ⧸ (X, n)` is
ring-isomorphic to `ZMod n`. -/
theorem quotientMixed_ringEquiv (n : ℕ) (hn : 0 < n) :
    Nonempty (RingEquiv (ℤ[X] ⧸ Ideal.span ({(X : ℤ[X]), (n : ℤ[X])} : Set ℤ[X])) (ZMod n)) :=
  sorry

end Ch7.Exercise_7_6_12
