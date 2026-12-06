/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Coeff

/-!
# Example 7.3.1: a few polynomials and their sums and products

Over `ℤ`, the source defines the polynomials
`a = 3 + X²`, `b = 1 + 2X - X³`, `c = 5`, `d = 1 + X`, `e = X`, `f = 4X³`,
and records the three displayed calculations. The concrete data are the definitions
`Ch7.example_7_3_1_a` through `Ch7.example_7_3_1_f`; the displayed identities are separate
theorems over mathlib's canonical carrier `Polynomial ℤ`.

All theorem bodies are `:= sorry`: this is the statement stage.
-/

public section

namespace Ch7

open Polynomial

/-- Example 7.3.1. The source polynomial `a = 3 + X²` over `ℤ`. -/
noncomputable def example_7_3_1_a : Polynomial ℤ :=
  Polynomial.C 3 + Polynomial.X ^ 2

/-- Example 7.3.1. The source polynomial `b = 1 + 2X - X³` over `ℤ`. -/
noncomputable def example_7_3_1_b : Polynomial ℤ :=
  Polynomial.C 1 + Polynomial.C 2 * Polynomial.X - Polynomial.X ^ 3

/-- Example 7.3.1. The source polynomial `c = 5` over `ℤ`. -/
noncomputable def example_7_3_1_c : Polynomial ℤ :=
  Polynomial.C 5

/-- Example 7.3.1. The source polynomial `d = 1 + X` over `ℤ`. -/
noncomputable def example_7_3_1_d : Polynomial ℤ :=
  Polynomial.C 1 + Polynomial.X

/-- Example 7.3.1. The source polynomial `e = X` over `ℤ`. -/
noncomputable def example_7_3_1_e : Polynomial ℤ :=
  Polynomial.X

/-- Example 7.3.1. The source polynomial `f = 4X³` over `ℤ`. -/
noncomputable def example_7_3_1_f : Polynomial ℤ :=
  Polynomial.C 4 * Polynomial.X ^ 3

/-- The coefficient law for `a = 3 + X²`: coefficient `0` is `3`, coefficient `2` is `1`,
and all other coefficients vanish. -/
theorem example_7_3_1_a_coeff (i : ℕ) :
    example_7_3_1_a.coeff i = if i = 0 then 3 else if i = 2 then 1 else 0 :=
  sorry

/-- The coefficient law for `f = 4X³`: coefficient `3` is `4` and all other coefficients
vanish. -/
theorem example_7_3_1_f_coeff (i : ℕ) :
    example_7_3_1_f.coeff i = if i = 3 then 4 else 0 :=
  sorry


/-- Example 7.3.1 (1). The displayed sum `a + b = 4 + 2X + X² - X³`. -/
theorem example_7_3_1_add :
    example_7_3_1_a + example_7_3_1_b =
      Polynomial.C 4 + Polynomial.C 2 * Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 :=
  sorry

/-- Example 7.3.1 (2). The displayed product `a · b = 3 + 6X + X² - X³ - X⁵`. -/
theorem example_7_3_1_mul :
    example_7_3_1_a * example_7_3_1_b =
      Polynomial.C 3 + Polynomial.C 6 * Polynomial.X + Polynomial.X ^ 2 - Polynomial.X ^ 3 -
        Polynomial.X ^ 5 :=
  sorry

/-- Example 7.3.1 (3). The displayed calculation `c·d + e·f = 5 + 5X + 4X⁴`. -/
theorem example_7_3_1_mixed :
    example_7_3_1_c * example_7_3_1_d + example_7_3_1_e * example_7_3_1_f =
      Polynomial.C 5 + Polynomial.C 5 * Polynomial.X + Polynomial.C 4 * Polynomial.X ^ 4 :=
  sorry

/-- Example 7.3.1. The coefficient law for `b = 1 + 2X - X³`: coefficient `0` is `1`,
coefficient `1` is `2`, coefficient `3` is `-1`, and all other coefficients vanish. -/
theorem example_7_3_1_b_coeff (i : ℕ) :
    example_7_3_1_b.coeff i = if i = 0 then 1 else if i = 1 then 2 else if i = 3 then -1 else 0 :=
  sorry

end Ch7

end
