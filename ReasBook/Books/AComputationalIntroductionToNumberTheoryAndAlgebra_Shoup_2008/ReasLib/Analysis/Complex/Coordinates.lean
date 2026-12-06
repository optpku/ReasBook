/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Complex.Basic

/-!
# Real coordinates of a complex number

Every complex number `z` has a unique presentation `z = a + b * I` with real coordinates
`a b : ℝ`, and addition and multiplication are computed coordinatewise by the usual rules
`(a + b * I) + (a' + b' * I) = (a + a') + (b + b') * I` and
`(a + b * I) * (a' + b' * I) = (a * a' - b * b') + (a * b' + a' * b) * I`.
-/

namespace ReasLib.Complex

/-- Every complex number `z` is uniquely `z = a + b * I` with real coordinates `a b : ℝ`. -/
public theorem existsUnique_eq_ofReal_add_im_mul_I (z : ℂ) :
    ∃! ab : ℝ × ℝ, z = (ab.1 : ℂ) + ab.2 * Complex.I := sorry

/-- Coordinate addition: `(a + b * I) + (a' + b' * I) = (a + a') + (b + b') * I`. -/
public theorem ofReal_add_im_mul_I_add (a b a' b' : ℝ) :
    ((a : ℂ) + b * Complex.I) + ((a' : ℂ) + b' * Complex.I) =
      ((a + a' : ℝ) : ℂ) + (b + b') * Complex.I := sorry

/-- Coordinate multiplication:
`(a + b * I) * (a' + b' * I) = (a * a' - b * b') + (a * b' + a' * b) * I`. -/
public theorem ofReal_add_im_mul_I_mul (a b a' b' : ℝ) :
    ((a : ℂ) + b * Complex.I) * ((a' : ℂ) + b' * Complex.I) =
      ((a * a' - b * b' : ℝ) : ℂ) + (a * b' + a' * b) * Complex.I := sorry

end ReasLib.Complex
