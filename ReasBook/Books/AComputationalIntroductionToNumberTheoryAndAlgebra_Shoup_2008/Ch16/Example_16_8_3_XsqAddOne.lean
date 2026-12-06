/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Data.Real.Basic
public import Mathlib.RingTheory.AdjoinRoot

/-!
# The real polynomial `X ^ 2 + 1`: no real root, irreducible, quotient is a field

Shoup, Example 16.15 (carried under this item's label `Example 16.8.3`): the polynomial
`X ^ 2 + 1` is irreducible over `ℝ` because it has no real root, as `-1` is not a square of a real
number; hence `ℝ[X] / (X ^ 2 + 1)` is a field.

This module owns the primitive real-polynomial facts, so consumers of `X ^ 2 + 1` need not import
the concrete identification with `ℂ` from the source-facing item.
-/

@[expose] public section

open Polynomial

namespace Ch16

/-- The polynomial `X ^ 2 + 1` over `ℝ` is monic, so the low-degree root criterion applies to it. -/
theorem example_16_8_3_xsqAddOne_monic : Monic ((X : ℝ[X]) ^ 2 + 1) := sorry

/-- Example 16.8.3 (1): a real number `x` is a root of `X ^ 2 + 1` exactly when `x ^ 2 = -1`, so
the root condition is precisely the impossibility that `-1` be a square of a real number. -/
theorem example_16_8_3_xsqAddOne_eval_eq_zero (x : ℝ) :
    ((X : ℝ[X]) ^ 2 + 1).eval x = 0 ↔ x ^ 2 = -1 := sorry

/-- Example 16.8.3 (1): the polynomial `X ^ 2 + 1` is irreducible over `ℝ`, since it would
otherwise have a real root, and `-1` is not the square of any real number. -/
theorem example_16_8_3_xsqAddOne_irreducible : Irreducible ((X : ℝ[X]) ^ 2 + 1) := sorry

/-- Example 16.8.3 (2): the quotient ring `ℝ[X] / (X ^ 2 + 1)` is a field. -/
theorem example_16_8_3_xsqAddOne_quotientField :
    IsField (ℝ[X] ⧸ Ideal.span ({((X : ℝ[X]) ^ 2 + 1)} : Set ℝ[X])) := sorry

end Ch16
