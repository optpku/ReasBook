/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_2_Euclid
public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_9_2_Table

/-!
# Exercise 4.9.2 (Shoup, Exercise 4.19): a rational within `10 ^ (-6)` of `π`

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 116.




The computation lives in `Ch4.Exercise_4_9_2_Table`: the source's decimal `3141592654 / 10 ^ 9`
(`truncatedDecimal`) and a table built as in Fig. 4.1, whose columns `fig41Remainder`,
`fig41Quotient`, `fig41S`, `fig41T` record the extended Euclidean algorithm on
`(10 ^ 9, 3141592654)` with their recurrence and Bézout certificates. The answer
`piConvergent = 355 / 113` is read off row `6` of that table (`piConvergent_eq_fig41`). The generic
Euclidean machinery is in
`Ch4.Exercise_4_9_2_Euclid` (`Step`, `Table`, `abs_sub_pi_le_of_ratio`).

The source's own Fig. 4.1 is the table of Example 4.5 (a Euclidean run on `(10 ^ 7, 7197183)`), and
it is not the table computed for this exercise.

The labeled entries below state the source's answer atomically: `355 / 113` is the exact value of
the source's fraction, it is in lowest terms with denominator `113 < 1000`, it is within
`10 ^ (-6)` of the source's decimal input and of `π`, and it is the value read off row `6` of the
Fig. 4.1-style table for the pi decimal.
The error against the decimal input is stated at the sharper exact bound
`3 / 1130000000 < 1667 * 10 ^ (-10)`.
-/

public section

open RationalReconstruction.PiExercises

/-- Exercise 4.9.2 (1): the rational number calculated by Euclid's algorithm from the source's
decimal is `355 / 113`, the exact value of the source's printed fraction. -/
theorem exercise_4_9_2_1 : (piConvergent : ℚ) = (355 : ℚ) / 113 :=
  sorry

/-- Exercise 4.9.2 (2): the answer `355 / 113` is in lowest terms, so its denominator is `113`. -/
theorem exercise_4_9_2_2 : piConvergent.den = 113 :=
  sorry

/-- Exercise 4.9.2 (3): the source asks for a rational of denominator less than `1000`; the
answer's denominator `113` satisfies this bound. -/
theorem exercise_4_9_2_3 : piConvergent.den < 1000 :=
  sorry

/-- Exercise 4.9.2 (4): the exact error of the answer against the source's decimal input
`3141592654 / 10 ^ 9` is `3 / 1130000000`. -/
theorem exercise_4_9_2_4 :
    |(3141592654 : ℚ) / 1000000000 - piConvergent| = 3 / 1130000000 :=
  sorry

/-- Exercise 4.9.2 (5): the answer `355 / 113` is within `10 ^ (-6)` of the source's decimal
input `3141592654 / 10 ^ 9`, with no estimate on `π` required. -/
theorem exercise_4_9_2_5 :
    |(3141592654 : ℚ) / 1000000000 - piConvergent| < 1 / 1000000 :=
  sorry

/-- Exercise 4.9.2 (6): the answer `355 / 113` is within `10 ^ (-6)` of `π`. -/
theorem exercise_4_9_2_6 : |Real.pi - (piConvergent : ℝ)| < 1 / 1000000 :=
  sorry

/-- Exercise 4.9.2 (7): the answer `355 / 113` is the rational read off row `6` of the Lean
Euclidean table `fig41Convergent`, the table built as in Fig. 4.1 for the source's decimal input. -/
theorem exercise_4_9_2_7 : fig41Convergent 6 = (355 : ℚ) / 113 :=
  sorry

-- Exercise 4.9.2: the decimal input, the Fig. 4.1-style table and its certificate API.
#check @truncatedDecimal
#check @truncatedDecimal_eq
#check @truncatedDecimal_abs_sub_pi
#check @fig41Remainder
#check @fig41Quotient
#check @fig41S
#check @fig41T
#check @fig41_recurrence
#check @fig41_coeff_recurrence
#check @fig41_coeffT_recurrence
#check @fig41Quotient_eq
#check @fig41_bezout
#check @fig41Convergent
#check @table_convergent_four
#check @table_den_lt
#check @fig41Table
#check @fig41Table_convergent
#check @piConvergent
#check @piConvergent_eq_fig41
#check @piConvergent_den
#check @piConvergent_den_lt
#check @piConvergent_room
#check @piConvergent_ratio
#check @abs_sub_pi_le_of_ratio
#check @Step.convergent
#check @Table.convergent
#check @Table.error

end
