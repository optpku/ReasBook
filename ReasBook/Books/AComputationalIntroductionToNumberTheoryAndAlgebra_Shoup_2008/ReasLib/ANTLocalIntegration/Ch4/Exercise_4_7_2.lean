/-
Authors: Yankun Wang
-/

module

public import AComputationalIntroductionToNumberTheoryAndAlgebra_Shoup_2008.Ch4.Exercise_4_7_2_ErrorTerm

/-!
# Exercise 4.7.2 (source §4.6.1): the EEA convergents are good approximations to `b / n`

Source passage (Shoup, §4.6.1, continuing Example 4.5 / Fig. 4.1):

See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 112.




See Shoup, *A Computational Introduction to Number Theory and Algebra* (2008), PDF p. 112.


The reusable datum and the error-term identity live in the sibling
`Ch4.Exercise_4_7_2_ErrorTerm`: the EEA state `ReconstructionState`, its convergent
`convergent S i = -s i / t i`, its error term `errorTerm S i = b / n + s i / t i`, the identity
`errorTerm_eq : errorTerm S i = |r i| / (|t i| * n)`, and the concrete Fig. 4.1 table `fig41`
(`n = 10 ^ 7`, `b = 7197183`). This target file records the labeled source-facing claims for
Bob's concrete data.

Clause map for this label:

* (1) the single approximation `b / n ≈ 5 / 7` with absolute error `< 6 / 1000`;
* (2)–(6) the five listed error terms, as exact rationals, strictly decreasing in absolute value.

The printed decimals are truncations of exact rationals, so clauses (2)–(6) assert the exact
rational values and the strict monotonicity of `|errorTerm fig41 i|`; the docstrings record the
source's rounded numbers alongside. The first claim (1) is stated with the source's plain `5 / 7`
as the Lean statement of `fig41.errorTerm 5 = |7197183 / 10000000 - 5 / 7|` together with the
bridge `-s 5 / t 5 = 5 / 7`.
-/

public section

open ReconstructionState

/-- Exercise 4.7.2 (2): the first listed error term of Fig. 4.1 is exactly `7197183 / 10000000`
(source: the first listed value, approximately `0.72`). -/
theorem fig41_errorTerm_one : errorTerm fig41 1 = (7197183 : ℚ) / 10000000 :=
  sorry

/-- Exercise 4.7.2 (3): the second error term of Fig. 4.1 is exactly `-2802817 / 10000000`
(source: approximately `-0.28`). -/
theorem fig41_errorTerm_two : errorTerm fig41 2 = -(2802817 : ℚ) / 10000000 :=
  sorry

/-- Exercise 4.7.2 (4): the third error term of Fig. 4.1 is exactly `1591549 / 30000000`
(source: approximately `0.053`). -/
theorem fig41_errorTerm_three : errorTerm fig41 3 = (1591549 : ℚ) / 30000000 :=
  sorry

/-- Exercise 4.7.2 (5): the fourth error term of Fig. 4.1 is exactly `-302817 / 10000000`
(source: approximately `-0.03`). -/
theorem fig41_errorTerm_four : errorTerm fig41 4 = -(302817 : ℚ) / 10000000 :=
  sorry

/-- Exercise 4.7.2 (6): the fifth error term of Fig. 4.1 is exactly `380281 / 70000000`
(source: approximately `0.0054`). -/
theorem fig41_errorTerm_five : errorTerm fig41 5 = (380281 : ℚ) / 70000000 :=
  sorry

/-- Auxiliary facts for Exercise 4.7.2: collected form of the five atomic clauses above — the five
error terms `errorTerm fig41 i`, `i = 1, …, 5`, are exactly
`7197183 / 10000000, -2802817 / 10000000, 1591549 / 30000000, -302817 / 10000000,
380281 / 70000000`, the exact rationals behind the source's displayed approximations
`0.72, -0.28, 0.053, -0.03, 0.0054`. -/
theorem fig41_errorTerm_values :
    errorTerm fig41 1 = (7197183 : ℚ) / 10000000
      ∧ errorTerm fig41 2 = -(2802817 : ℚ) / 10000000
      ∧ errorTerm fig41 3 = (1591549 : ℚ) / 30000000
      ∧ errorTerm fig41 4 = -(302817 : ℚ) / 10000000
      ∧ errorTerm fig41 5 = (380281 : ℚ) / 70000000 :=
  sorry

/-- Auxiliary facts for Exercise 4.7.2: the error terms of Fig. 4.1 for `i = 1, …, 5` are strictly
decreasing in absolute value — the source's "very good approximations" — i.e.
`|errorTerm fig41 1| > |errorTerm fig41 2| > ⋯ > |errorTerm fig41 5|`. -/
theorem fig41_errorTerm_abs_strictAnti :
    |errorTerm fig41 1| > |errorTerm fig41 2|
      ∧ |errorTerm fig41 2| > |errorTerm fig41 3|
      ∧ |errorTerm fig41 3| > |errorTerm fig41 4|
      ∧ |errorTerm fig41 4| > |errorTerm fig41 5| :=
  sorry

/-- Auxiliary facts for Exercise 4.7.2: the source's own convergent for row `5`,
`-s 5 / t 5 = 5 / 7`. This is the
"very simple" fraction of the source's closing sentence, obtained from the Fig. 4.1 row
`s 5 = -5`, `t 5 = 7` (with `Rat.divInt_neg` and `Rat.divInt_eq_div`). -/
theorem fig41_convergent_five : convergent fig41 5 = (5 : ℚ) / 7 :=
  sorry

/-- Auxiliary facts for Exercise 4.7.2: Bob's "complicated" fraction `b / n = 7197183 / 10000000`
is approximated by the "very simple" fraction `5 / 7` with absolute error strictly less than
`6 / 1000`. The error is exactly `|errorTerm fig41 5| = 380281 / 70000000 ≈ 0.0054`, hence
`< 0.006`, and by `fig41_convergent_five` this is the same as the source's
`|b / n - (-s 5 / t 5)| < 0.006`. -/
theorem fig41_approx_five_over_seven :
    |(7197183 : ℚ) / 10000000 - 5 / 7| < 6 / 1000 :=
  sorry

/-- Exercise 4.7.2 (1): the first claim in the source's own presentation — the absolute error of
the convergent `-s 5 / t 5 = convergent fig41 5` is `|errorTerm fig41 5| < 6 / 1000`, i.e. the
source's `|b / n - (-s 5 / t 5)| < 0.006`. -/
theorem fig41_abs_error_lt :
    |errorTerm fig41 5| < 6 / 1000 :=
  sorry

end

-- Canonical anchors for this item: the EEA state owner and its data/identity API, plus the exact
-- rational arithmetic behind the source's error terms.
#check ReconstructionState
#check convergent
#check errorTerm
#check errorTerm_eq
#check errorTerm_abs_sub
#check modEq_identity
#check fig41
#check Rat.divInt
#check abs_div
#check Int.ModEq
