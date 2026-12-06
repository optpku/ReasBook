/-
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Elementary inequalities for the exponential and logarithm

Several standard estimates for `Real.exp` and `Real.log` valid near the origin:

- `1 + x ≤ exp x` for every real `x`, and `log (1 + x) ≤ x` for `x > -1`;
- `exp (-x) ≤ 1 - x + x ^ 2 / 2` for `x ≥ 0`, and `-x ≤ log (1 - x + x ^ 2 / 2)`;
- for `0 ≤ x ≤ 1 / 2`, the chain `1 - x ≥ exp (-x - x ^ 2) ≥ exp (-2 * x)`, together with
  the logarithmic chain `log (1 - x) ≥ -x - x ^ 2 ≥ -2 * x`.

The exponential bounds follow from Taylor's formula with remainder applied to `exp`, and the
logarithmic bounds are obtained by taking logarithms of the exponential ones.
-/

@[expose] public section

namespace Real

/-- For every real `x > -1`, `log (1 + x) ≤ x`. -/
theorem log_one_add_le_self (x : ℝ) (hx : -1 < x) : Real.log (1 + x) ≤ x :=
  sorry

/-- For every real `x ≥ 0`, `exp (-x) ≤ 1 - x + x ^ 2 / 2`. -/
theorem exp_neg_le_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) : Real.exp (-x) ≤ 1 - x + x ^ 2 / 2 :=
  sorry

/-- For every real `x ≥ 0`, `-x ≤ log (1 - x + x ^ 2 / 2)`. -/
theorem neg_le_log_one_sub_add_sq (x : ℝ) (hx : 0 ≤ x) :
    -x ≤ Real.log (1 - x + x ^ 2 / 2) :=
  sorry

/-- For every real `x` with `0 ≤ x` and `x ≤ 1 / 2`, `exp (-x - x ^ 2) ≤ 1 - x`. -/
theorem exp_neg_sub_sq_le_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-x - x ^ 2) ≤ 1 - x :=
  sorry

/-- For every real `x` with `0 ≤ x` and `x ≤ 1 / 2`, `exp (-2 * x) ≤ exp (-x - x ^ 2)`. -/
theorem exp_neg_two_mul_le_exp_neg_sub_sq (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    Real.exp (-2 * x) ≤ Real.exp (-x - x ^ 2) :=
  sorry

/-- For every real `x` with `0 ≤ x` and `x ≤ 1 / 2`, `-x - x ^ 2 ≤ log (1 - x)`. -/
theorem neg_sub_sq_le_log_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -x - x ^ 2 ≤ Real.log (1 - x) :=
  sorry

/-- For every real `x` with `0 ≤ x` and `x ≤ 1 / 2`, `-2 * x ≤ log (1 - x)`. -/
theorem neg_two_mul_le_log_one_sub (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -2 * x ≤ Real.log (1 - x) :=
  sorry

end Real
