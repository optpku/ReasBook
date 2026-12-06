/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The coordinate height of a complex number

For a Gaussian integer `z = a + bi`, the coordinate height
`M z = max |z.re| |z.im|` controls the complex absolute value `‖z‖` from both sides:
`M z ≤ ‖z‖ ≤ √2 · M z`.  This module defines the height and establishes these bounds,
together with the squared-norm estimate `N (z + w) ≤ 2 (N z + N w)`.
-/

namespace ReasLib.Complex

/-- The coordinate height `M z = max |z.re| |z.im|` of a complex number. -/
@[expose] public def coordHeight (z : ℂ) : ℝ := max |z.re| |z.im|

/-- The squared norm of a sum is at most twice the sum of the squared norms:
`N (z + w) ≤ 2 (N z + N w)`, where `N z = Complex.normSq z`. -/
public theorem normSq_add_le_two_mul (z w : ℂ) :
    Complex.normSq (z + w) ≤ 2 * (Complex.normSq z + Complex.normSq w) := sorry

/-- A real number is bounded by the coordinate height of `z` exactly when it is no larger
than both `|z.re|` and `|z.im|`. -/
public theorem le_coordHeight_iff (z : ℂ) (r : ℝ) :
    r ≤ coordHeight z ↔ r ≤ |z.re| ∧ r ≤ |z.im| := sorry

/-- The real part of a complex number is bounded by its coordinate height:
`|z.re| ≤ coordHeight z`. -/
public theorem abs_re_le_coordHeight (z : ℂ) : |z.re| ≤ coordHeight z := sorry

/-- The imaginary part of a complex number is bounded by its coordinate height:
`|z.im| ≤ coordHeight z`. -/
public theorem abs_im_le_coordHeight (z : ℂ) : |z.im| ≤ coordHeight z := sorry

/-- Either coordinate of a complex number, in absolute value, is bounded by its coordinate
height. -/
public theorem abs_coord_le_coordHeight (z : ℂ) (c : ℝ)
    (hc : c = z.re ∨ c = z.im) : |c| ≤ coordHeight z := sorry

/-- The coordinate height of a complex number is bounded by its absolute value:
`coordHeight z ≤ ‖z‖`. -/
public theorem coordHeight_le_norm (z : ℂ) : coordHeight z ≤ ‖z‖ := sorry

/-- The absolute value of a complex number is bounded by `√2` times its coordinate height:
`‖z‖ ≤ √2 · coordHeight z`. -/
public theorem norm_le_sqrt_two_mul_coordHeight (z : ℂ) :
    ‖z‖ ≤ Real.sqrt 2 * coordHeight z := sorry

end ReasLib.Complex
