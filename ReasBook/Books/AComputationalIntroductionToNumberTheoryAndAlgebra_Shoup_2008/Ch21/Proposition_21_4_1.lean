/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.Complex.Exponential
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.ReasLib.Analysis.SpecialFunctions.RealInequalities

/-!
# Proposition 21.4.1 (book: Appendix A1): some handy inequalities

Source (Shoup, Appendix A1, keyed as Proposition 21.4.1): three families of inequalities
involving the exponential and logarithm functions.

(i) For all real `x`, `1 + x ≤ e ^ x`; equivalently, for `x > -1`, `log (1 + x) ≤ x`.
(ii) For all real `x ≥ 0`, `e ^ (-x) ≤ 1 - x + x ^ 2 / 2`; equivalently,
`-x ≤ log (1 - x + x ^ 2 / 2)`.
(iii) For all real `x` with `0 ≤ x ≤ 1 / 2`, `1 - x ≥ e ^ (-x - x ^ 2) ≥ e ^ (-2 * x)`;
equivalently, `log (1 - x) ≥ -x - x ^ 2 ≥ -2 * x`.

Clause (i) in exponential form is the canonical mathlib fact `Real.add_one_le_exp`. The remaining
inequalities are owned by `ReasLib/Analysis/SpecialFunctions/RealInequalities.lean` and are recorded
below as typed checks.

The closing sentence of the source (Taylor's formula with remainder for `e ^ x`, and the Taylor
series of `log (1 - x)`) is a proof hint and is not formalized here.
-/

@[expose] public section

open Real

/- Proposition 21.4.1 (1): for all real `x`, `1 + x ≤ exp x`. -/
#check (Real.add_one_le_exp : ∀ x : ℝ, x + 1 ≤ Real.exp x)

/- Proposition 21.4.1 (1): for `x > -1`, `log (1 + x) ≤ x`. -/
#check (Real.log_one_add_le_self : ∀ x : ℝ, -1 < x → Real.log (1 + x) ≤ x)

/- Proposition 21.4.1 (2): for `x ≥ 0`, `exp (-x) ≤ 1 - x + x ^ 2 / 2`. -/
#check (Real.exp_neg_le_one_sub_add_sq : ∀ x : ℝ, 0 ≤ x → Real.exp (-x) ≤ 1 - x + x ^ 2 / 2)

/- Proposition 21.4.1 (2): for `x ≥ 0`, `-x ≤ log (1 - x + x ^ 2 / 2)`. -/
#check (Real.neg_le_log_one_sub_add_sq :
  ∀ x : ℝ, 0 ≤ x → -x ≤ Real.log (1 - x + x ^ 2 / 2))

/- Proposition 21.4.1 (3): for `0 ≤ x ≤ 1 / 2`, `exp (-x - x ^ 2) ≤ 1 - x`. -/
#check (Real.exp_neg_sub_sq_le_one_sub :
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-x - x ^ 2) ≤ 1 - x)

/- Proposition 21.4.1 (3): for `0 ≤ x ≤ 1 / 2`, `exp (-2 * x) ≤ exp (-x - x ^ 2)`. -/
#check (Real.exp_neg_two_mul_le_exp_neg_sub_sq :
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → Real.exp (-2 * x) ≤ Real.exp (-x - x ^ 2))

/- Proposition 21.4.1 (3): for `0 ≤ x ≤ 1 / 2`, `-x - x ^ 2 ≤ log (1 - x)`. -/
#check (Real.neg_sub_sq_le_log_one_sub :
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → -x - x ^ 2 ≤ Real.log (1 - x))

/- Proposition 21.4.1 (3): for `0 ≤ x ≤ 1 / 2`, `-2 * x ≤ log (1 - x)`. -/
#check (Real.neg_two_mul_le_log_one_sub :
  ∀ x : ℝ, 0 ≤ x → x ≤ 1 / 2 → -2 * x ≤ Real.log (1 - x))
