/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Theorem_3_7_2
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch3.Exercise_3_7_4

/-! The transition to the general division case in §3.3.4 invokes
Theorem 3.2. The normalized running block in Figure 3.1 is one application. -/

@[expose] public section
namespace Ch3

/-- For positive truncated divisor, the high-order quotient is between the
actual quotient and that quotient plus two. The tolerance is written without
division as (x \leq 2y'y). -/
theorem remark_3_7_6_high_order_estimate (x y x' y' s t : ℤ) (n : ℕ)
    (hx : 0 ≤ x) (hxdecomp : x = x' * 2 ^ n + s) (hxs : 0 ≤ s) (hxs2 : s < 2 ^ n)
    (hy : 0 < y) (hy' : 0 < y') (hydecomp : y = y' * 2 ^ n + t)
    (hyt : 0 ≤ t) (hyt2 : t < 2 ^ n) (htol : x ≤ 2 * y' * y) :
    x / y ≤ x' / y' ∧ x' / y' ≤ x / y + 2 :=
  ediv_highOrderDigit_bounds x y x' y' s t n hx hxdecomp hxs hxs2 hy hy' hydecomp hyt hyt2 htol

/-- In the normalized loop, the estimate uses the truncated running block
and truncated divisor. The true digit is the quotient of the full block. -/
theorem remark_3_7_6_normalized_digit_estimate (B ell R b : ℕ) (hB : 1 < B) (hell : 0 < ell)
    (hb : B ^ (ell - 1) ≤ b) (hblen : b < B ^ ell)
    (hnormal : B ≤ 2 * (b / B ^ (ell - 1))) (hblock : R < b * B) :
    R / b ≤ ANT.Ch3.line4Estimate B ell R b ∧
      ANT.Ch3.line4Estimate B ell R b ≤ R / b + 2 :=
  ANT.Ch3.exercise_3_7_4 B ell R b hB hell hb hblen hnormal hblock

end Ch3
