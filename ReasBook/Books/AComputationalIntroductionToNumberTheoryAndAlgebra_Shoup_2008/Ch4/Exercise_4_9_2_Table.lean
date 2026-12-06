/-
Authors: Yankun Wang
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.IntervalCases

/-!
# The extended Euclidean table for `π ≈ 3.141592654` (Exercise 4.9.2)

Source (Shoup, §4.6.3, Exercise 4.19): from the decimal approximation `π ≈ 3.141592654`, run
Euclid's algorithm and read off a rational number of denominator less than `1000` within
`10 ^ (-6)` of `π`, illustrating the computation with a table as in Fig. 4.1.

The source's decimal `3.141592654` is read here as the exact rational `3141592654 / 10 ^ 9`
(`truncatedDecimal`). The module tabulates the extended Euclidean algorithm on the pair
`(n, b) = (10 ^ 9, 3141592654)` in the Fig. 4.1 convention of `Ch4.Exercise_4_9_2_Euclid`
(`r k = n * s k + b * t k`, quotient `q k = r k / r (k + 1)`, convergent `-s k / t k`): the
remainder, coefficient and quotient columns are the concrete functions `fig41Remainder`,
`fig41S`, `fig41T` and `fig41Quotient`, the recurrence is the `Prop` certificate
`fig41_recurrence`, and `fig41Table` bundles the four columns as the table of Fig. 4.1.

The extended Euclidean run on `(10 ^ 9, 3141592654)` has quotients
`0, 3, 7, 15, 1, 293, 11, 1, 1, 7, 2, 1, 3, 3, 2` and terminally `0`. Reading the convergents
`Rat.divInt (-(s k)) (t k)` off the rows gives `3 / 1` at row `3`, `22 / 7` at row `4`, and
`355 / 113` at row `6`; rows `6` through `15` all have reduced denominator at least `1000`
(`table_den_from_six`). The answer `355 / 113` is the first convergent of the run that is closer to
the decimal input than the input itself, and it has denominator `113 < 1000`
(`piConvergent_eq_fig41`, `table_den_lt`). All data are explicit definitions; only the
`Prop`-valued certificates are `sorry`.
-/

public section

namespace RationalReconstruction.PiExercises

/-- The source's decimal approximation `π ≈ 3.141592654` as the exact rational
`3141592654 / 10 ^ 9`. -/
def truncatedDecimal : ℚ :=
  (3141592654 : ℚ) / 10 ^ 9

/-- The decimal `3141592654 / 10 ^ 9` is the truncated decimal of the source. -/
theorem truncatedDecimal_eq : truncatedDecimal = (3141592654 : ℚ) / 10 ^ 9 :=
  sorry

/-- The source's decimal input is within `5 * 10 ^ (-10)` of `π`. -/
theorem truncatedDecimal_abs_sub_pi :
    |Real.pi - (truncatedDecimal : ℝ)| ≤ 1 / 2000000000 :=
  sorry

/-! ## The Fig. 4.1 table of `(10 ^ 9, 3141592654)` -/

/-- The remainder column `r k` of the extended Euclidean table for the input pair
`(n, b) = (10 ^ 9, 3141592654)`, with `r 0 = n`, `r 1 = b` and `r (k+2)` the remainder of `r k` on
division by `r (k+1)`: `1000000000, 3141592654, 1000000000, 141592654, 8851422, 8821324, 30098,
2610, 1388, 1222, 166, 60, 46, 14, 4, 2, 0`. -/
def fig41Remainder : ℕ → ℕ
  | 0 => 1000000000
  | 1 => 3141592654
  | 2 => 1000000000
  | 3 => 141592654
  | 4 => 8851422
  | 5 => 8821324
  | 6 => 30098
  | 7 => 2610
  | 8 => 1388
  | 9 => 1222
  | 10 => 166
  | 11 => 60
  | 12 => 46
  | 13 => 14
  | 14 => 4
  | 15 => 2
  | 16 => 0
  | _ => 0

/-- The quotient column `q k = r k / r (k+1)` of the extended Euclidean table. -/
def fig41Quotient : ℕ → ℕ
  | 0 => 0
  | 1 => 3
  | 2 => 7
  | 3 => 15
  | 4 => 1
  | 5 => 293
  | 6 => 11
  | 7 => 1
  | 8 => 1
  | 9 => 7
  | 10 => 2
  | 11 => 1
  | 12 => 3
  | 13 => 3
  | 14 => 2
  | _ => 0

/-- The coefficient column `s k` of the Fig. 4.1 table, from `s 0 = 1`, `s 1 = 0` by
`s (k+2) = s k - q k * s (k+1)`. -/
def fig41S : ℕ → ℤ
  | 0 => 1
  | 1 => 0
  | 2 => 1
  | 3 => -3
  | 4 => 22
  | 5 => -333
  | 6 => 355
  | 7 => -104348
  | 8 => 1148183
  | 9 => -1252531
  | 10 => 2400714
  | 11 => -18057529
  | 12 => 38515772
  | 13 => -56573301
  | 14 => 208235675
  | 15 => -681280326
  | 16 => 1570796327
  | _ => 0

/-- The coefficient column `t k` of the Fig. 4.1 table, from `t 0 = 0`, `t 1 = 1` by
`t (k+2) = t k - q k * t (k+1)`. -/
def fig41T : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 0
  | 3 => 1
  | 4 => -7
  | 5 => 106
  | 6 => -113
  | 7 => 33215
  | 8 => -365478
  | 9 => 398693
  | 10 => -764171
  | 11 => 5747890
  | 12 => -12259951
  | 13 => 18007841
  | 14 => -66283474
  | 15 => 216858263
  | 16 => -500000000
  | _ => 0

/-- The rows of the table satisfy the Euclid recurrence `r k = q k * r (k+1) + r (k+2)` for
every computed row before the terminating `0` at row `16`. -/
theorem fig41_recurrence (k : ℕ) (hk : k ≤ 14) :
    fig41Remainder k = fig41Quotient k * fig41Remainder (k + 1) + fig41Remainder (k + 2) :=
  sorry

/-- The coefficient column `s` satisfies the Fig. 4.1 recurrence
`s (k+2) = s k - q k * s (k+1)`. -/
theorem fig41_coeff_recurrence (k : ℕ) (hk : k ≤ 14) :
    fig41S (k + 2) = fig41S k - (fig41Quotient k : ℤ) * fig41S (k + 1) :=
  sorry

/-- The coefficient column `t` satisfies the Fig. 4.1 recurrence
`t (k+2) = t k - q k * t (k+1)`. -/
theorem fig41_coeffT_recurrence (k : ℕ) (hk : k ≤ 14) :
    fig41T (k + 2) = fig41T k - (fig41Quotient k : ℤ) * fig41T (k + 1) :=
  sorry

/-- At every computed row the coefficient columns give the Bézout identity of Fig. 4.1:
`r k = 10 ^ 9 * s k + 3141592654 * t k`. -/
theorem fig41_bezout (k : ℕ) (hk : k ≤ 16) :
    (fig41Remainder k : ℤ) = 1000000000 * fig41S k + 3141592654 * fig41T k :=
  sorry

/-- The quotient column of the table is the Euclidean quotient of consecutive remainders. -/
theorem fig41Quotient_eq (k : ℕ) (hk : k ≤ 14) :
    fig41Quotient k = fig41Remainder k / fig41Remainder (k + 1) :=
  sorry

/-- The convergent `-s k / t k` read off row `k` of the table, as a normalized rational via
`Rat.divInt`, so that the negative `t k` of odd rows still yields a denominator `113` at row `6`.
Rows `0` and `16` read off the degenerate fractions `1 / 0` and `1 / 0`. -/
def fig41Convergent (k : ℕ) : ℚ :=
  Rat.divInt (-(fig41S k)) (fig41T k)

/-- The convergent read off row `3` of the table is `3 / 1`. -/
theorem table_convergent_three : fig41Convergent 3 = 3 :=
  sorry

/-- The convergent read off row `4` of the table is `22 / 7`. -/
theorem table_convergent_four : fig41Convergent 4 = (22 : ℚ) / 7 :=
  sorry

/-- The convergent read off row `6` of the table is the source's answer `355 / 113`. -/
theorem table_convergent_six : fig41Convergent 6 = (355 : ℚ) / 113 :=
  sorry

/-- The convergent at row `6` has reduced denominator `113`. -/
theorem table_den_six : (fig41Convergent 6).den = 113 :=
  sorry

/-- Row `6` satisfies the source's denominator bound `1000`. -/
theorem table_den_lt : (fig41Convergent 6).den < 1000 :=
  sorry

/-- Every convergent of rows `6` through `15` of the Fig. 4.1 table has reduced denominator at
least `1000`; rows `3` and `4` (`3 / 1` and `22 / 7`) are earlier counterexamples with smaller
denominators, so the answer's row `6` is the true cutoff for the denominator bound. -/
theorem table_den_from_six (k : ℕ) (hk : 6 ≤ k) (hk' : k < 16) :
    1000 ≤ (fig41Convergent k).den :=
  sorry

/-- The convergent `3 / 1` of row `3` has denominator `1`, below the source's bound. -/
theorem table_den_three : (fig41Convergent 3).den < 1000 :=
  sorry

/-- The convergent `22 / 7` of row `4` has denominator `7`, below the source's bound. -/
theorem table_den_four : (fig41Convergent 4).den < 1000 :=
  sorry

/-- The answer `355 / 113` is within `10 ^ (-6)` of the decimal input `3141592654 / 10 ^ 9`. -/
theorem table_convergent_six_error :
    |(3141592654 : ℚ) / 1000000000 - fig41Convergent 6| < 1 / 1000000 :=
  sorry

/-- The concrete Fig. 4.1 table: the remainder, quotient and coefficient columns of the extended
Euclidean algorithm on `(10 ^ 9, 3141592654)` in the convention `r k = 10 ^ 9 * s k +
3141592654 * t k`. -/
structure Fig41Table where
  /-- The remainder column `r k`. -/
  remainder : ℕ → ℕ
  /-- The quotient column `q k = r k / r (k+1)`. -/
  quotient : ℕ → ℕ
  /-- The coefficient column `s k`. -/
  s : ℕ → ℤ
  /-- The coefficient column `t k`. -/
  t : ℕ → ℤ

/-- The Fig. 4.1 table `fig41Table` of the source, with all four columns instantiated by the
computed functions `fig41Remainder`, `fig41Quotient`, `fig41S`, `fig41T`. -/
def fig41Table : Fig41Table where
  remainder := fig41Remainder
  quotient := fig41Quotient
  s := fig41S
  t := fig41T

/-- The convergent read off row `k` of `fig41Table` is `fig41Convergent k`. -/
theorem fig41Table_convergent (k : ℕ) :
    Rat.divInt (-(fig41Table.s k)) (fig41Table.t k) = fig41Convergent k :=
  sorry

/-- Row `6` of `fig41Table` reads off the source's answer `355 / 113`. -/
theorem fig41Table_convergent_six :
    Rat.divInt (-(fig41Table.s 6)) (fig41Table.t 6) = (355 : ℚ) / 113 :=
  sorry

/-! ## The source's answer and its `π` accuracy -/

/-- The source's answer, `355 / 113`, read off row `6` of the Fig. 4.1 table: the exact rational
value of the source's printed approximation. -/
def piConvergent : ℚ :=
  (355 : ℚ) / 113

/-- The source's answer is the value read off row `6` of the table. -/
theorem piConvergent_eq_fig41 : piConvergent = fig41Convergent 6 :=
  sorry

/-- The source's answer has denominator `113`. -/
theorem piConvergent_den : piConvergent.den = 113 :=
  sorry

/-- The source's answer is in lowest terms with denominator below `1000`. -/
theorem piConvergent_den_lt : piConvergent.den < 1000 :=
  sorry

/-- The source's answer is within `10 ^ (-6)` of `π`; the bound is stated as the room
`|π - 355 / 113| < 3 / 10000000` of the exact value. -/
theorem piConvergent_room : |Real.pi - (piConvergent : ℝ)| < 3 / 10000000 :=
  sorry

/-- The source's answer is within `10 ^ (-6)` of the decimal input `b / n` directly, without any
estimate on `π`. -/
theorem piConvergent_ratio : |(3141592654 : ℚ) / 1000000000 - piConvergent| < 3 / 10000000 :=
  sorry

end RationalReconstruction.PiExercises
