/-
Authors: Yankun Wang
-/

module

public import Mathlib.Data.Int.ModEq
public import Mathlib.Tactic.NormNum

/-!
# Example 2.3.2: cancellation in congruences

The source shows that `5 * 2 ≡ 5 * (-4) [ZMOD 6]` can be cancelled to
`2 ≡ -4 [ZMOD 6]` because `gcd (5, 6) = 1`, whereas from `15 * 5 ≡ 15 * 3 [ZMOD 6]` one
cannot conclude `5 ≡ 3 [ZMOD 6]`; the correct conclusion is `5 ≡ 3 [ZMOD 2]`, the modulus
`6` divided by `gcd (15, 6) = 3`.

Both cancellations are instances of the general mathlib law
`Int.ModEq.cancel_right_div_gcd`, which is recalled here rather than restated.
-/

public section

/- Example 2.3.2: the general cancellation law of Theorem 2.5 (iii), namely
`a * c ≡ b * c [ZMOD m]` and `0 < m` give `a ≡ b [ZMOD m / gcd m c]`; the two cancellations
below instantiate it. -/
#check Int.ModEq.cancel_right_div_gcd

/-- Example 2.3.2 (1): congruence (2.4), `5 * 2 ≡ 5 * (-4) [ZMOD 6]`, with common factor
`c = 5` and modulus `m = 6`. -/
theorem fiveMulTwo_cong : (5 : ℤ) * 2 ≡ (5 : ℤ) * (-4) [ZMOD 6] := sorry

/-- Example 2.3.2 (2): since `gcd (5, 6) = 1`, the common factor `5` can be cancelled from
(2.4) to obtain `2 ≡ -4 [ZMOD 6]`; the ratio `6 / gcd 6 5 = 6` is the unchanged modulus. -/
theorem two_cong_negFour : (2 : ℤ) ≡ -4 [ZMOD 6] := sorry

/-- Example 2.3.2 (3): cancelling `5` from (2.4) gives `2 ≡ -4 [ZMOD 6]`, an instance of
`Int.ModEq.cancel_right_div_gcd` with `m = 6` and `c = 5`, where `6 / gcd 6 5 = 6`. -/
theorem cancelFive_four (h : (5 : ℤ) * 2 ≡ (5 : ℤ) * (-4) [ZMOD 6]) :
    (2 : ℤ) ≡ -4 [ZMOD 6] := sorry

/-- Example 2.3.2 (4): congruence (2.5), `15 * 5 ≡ 15 * 3 [ZMOD 6]`. -/
theorem fifteenMulFive_cong : (15 : ℤ) * 5 ≡ (15 : ℤ) * 3 [ZMOD 6] := sorry

/-- Example 2.3.2 (5): the common factor `15` cannot be fully cancelled modulo `6`; indeed
`5 ≢ 3 [ZMOD 6]`. -/
theorem not_five_cong_three_six : ¬ (5 : ℤ) ≡ 3 [ZMOD 6] := sorry

/-- Example 2.3.2 (6): since `gcd (15, 6) = 3`, cancelling `15` from (2.5) reduces the modulus
by that gcd, giving `5 ≡ 3 [ZMOD 2]`. -/
theorem five_cong_three_two : (5 : ℤ) ≡ 3 [ZMOD 2] := sorry

/-- Example 2.3.2 (7): cancelling `15` from (2.5) yields `5 ≡ 3 [ZMOD 2]`, an instance of
`Int.ModEq.cancel_right_div_gcd` with `m = 6` and `c = 15`, where `6 / gcd 6 15 = 2`. -/
theorem cancelFifteen_five_three_two
    (h : (15 : ℤ) * 5 ≡ (15 : ℤ) * 3 [ZMOD 6]) :
    (5 : ℤ) ≡ 3 [ZMOD 2] := sorry

end
