/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.FieldDivision
public import Mathlib.Algebra.GroupWithZero.Associated

/-!
# Irreducibility under reversal of polynomials

Reversal preserves irreducibility when the constant coefficient is nonzero
(Exercise 16.6, PDF p. 453). For example, the excluded polynomial `X` reverses to `1`.
-/

@[expose] public section

namespace Polynomial

/-- Reversal of the coefficients of an irreducible polynomial over a commutative integral
domain is again irreducible when the constant coefficient is nonzero. -/
theorem irreducible_reverse_of_domain {R : Type*} [CommRing R] [IsDomain R] {p : Polynomial R}
    (h : Irreducible p) (h₀ : p.coeff 0 ≠ 0) : Irreducible p.reverse := sorry

/-- Over a field, a polynomial is irreducible if and only if its coefficient reversal is
irreducible, provided its constant coefficient is nonzero. -/
theorem irreducible_reverse {F : Type*} [Field F] (p : Polynomial F)
    (h₀ : p.coeff 0 ≠ 0) :
    Irreducible p ↔ Irreducible p.reverse := sorry

end Polynomial
