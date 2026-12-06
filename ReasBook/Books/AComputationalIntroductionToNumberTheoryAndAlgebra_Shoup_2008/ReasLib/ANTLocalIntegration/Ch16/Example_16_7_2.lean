/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Polynomial.SpecificDegree

/-!
# Example 16.7.2: `X ^ 2 - 2` and `X ^ 3 - 2` are irreducible over `ℚ`

Source (printed as Example 16.13): the polynomials `f := X ^ 2 - 2` and `g := X ^ 3 - 2` in
`ℚ[X]` are both irreducible as polynomials over `ℚ`. The source derives this from the absence of
rational roots together with the degree-2/3 root criterion (Example 16.7.1).
-/

public section

open Polynomial

/-- Example 16.7.2 (1): the polynomial `f := X ^ 2 - 2` is irreducible as a polynomial over `ℚ`.
(The source prints this example as Example 16.13.) -/
theorem example_16_7_2_X_sq_sub_two_irreducible :
    Irreducible (X ^ 2 - C (2 : ℚ)) := sorry

/-- Example 16.7.2 (2): the polynomial `g := X ^ 3 - 2` is irreducible as a polynomial over `ℚ`.
(The source prints this example as Example 16.13.) -/
theorem example_16_7_2_X_cube_sub_two_irreducible :
    Irreducible (X ^ 3 - C (2 : ℚ)) := sorry

end
