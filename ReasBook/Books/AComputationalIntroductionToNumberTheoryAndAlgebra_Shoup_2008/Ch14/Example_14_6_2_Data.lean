/-
Authors: Yankun Wang
-/

module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Example 14.6.2: the concrete input matrix over `ℤ₃`

The source writes the entries of a matrix over `ℤ₃` as equivalence classes `[a]`; here they are
the corresponding numerals `a` in `ZMod 3`. This module only records the concrete input matrix of
Example 14.6.2, so that later items about Gaussian elimination may reuse it without importing the
example's displayed-state statement surface.
-/

public section

namespace Matrix.GaussianElimination

/-- The input matrix of Example 14.6.2 over `ℤ₃`: the rows are `(0, 1, 1)`, `(2, 1, 2)`, and
`(2, 2, 0)`, where a source entry `[a]` is the numeral `a` in `ZMod 3`. -/
def example14_6_2A : Matrix (Fin 3) (Fin 3) (ZMod 3) := !![0, 1, 1; 2, 1, 2; 2, 2, 0]

/-- The entry formula for the input matrix of Example 14.6.2. -/
theorem example14_6_2A_apply (i j : Fin 3) :
    example14_6_2A i j = !![0, 1, 1; 2, 1, 2; 2, 2, 0] i j := sorry

/-- The upper-left entry of the input matrix of Example 14.6.2 is `0`. -/
theorem example14_6_2A_zero_zero : example14_6_2A 0 0 = 0 := sorry

end Matrix.GaussianElimination
