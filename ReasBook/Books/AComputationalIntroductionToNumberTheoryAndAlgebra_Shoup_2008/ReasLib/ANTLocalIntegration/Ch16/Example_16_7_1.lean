/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Example 16.7.1: low-degree irreducible polynomials over a field

Source (printed as Example 16.12): for a polynomial `p ∈ F[X]` of degree `2` or `3` over a
field `F`, `p` is irreducible if and only if `p` has no root in `F`. The root-free criterion is
mathlib's `Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three`, phrased through the root
multiset; the labeled entry is a thin bridge to the root-element form `Polynomial.IsRoot`.
-/

public section

open Polynomial

universe u

/-- Example 16.7.1: let `p ∈ F[X]` be a polynomial of degree `2` or `3` over a field `F`. Then
`p` is irreducible if and only if `p` has no roots in `F`. (The source prints this as
Example 16.12.) This root-element form bridges mathlib's root-multiset criterion
`Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three`. -/
theorem example_16_7_1 {F : Type u} [Field F] {p : Polynomial F}
    (hdeg : p.natDegree = 2 ∨ p.natDegree = 3) :
    Irreducible p ↔ ∀ x : F, ¬ p.IsRoot x := sorry

end
